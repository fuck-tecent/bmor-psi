import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.VendorSieve
import Conjectures.TwinPrimes.UnconditionalShort

namespace ChenG3SwitchedUpper
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
noncomputable section
def blockStart (N : ℕ) (τ ρ : ℝ) (j : ℕ) : ℝ :=
  (N : ℝ) ^ τ * ρ ^ j

def numBlocks (N : ℕ) (τ ρ : ℝ) : ℕ :=
  ⌊((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ⌋₊ + 1

def Iblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun r => r.Prime ∧ blockStart N τ ρ j ≤ (r : ℝ) ∧
    (r : ℝ) < ρ * blockStart N τ ρ j)

def Jblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun q => q.Prime ∧ blockStart N τ ρ j < (q : ℝ) ∧
    (q : ℝ) ≤ (N : ℝ) / blockStart N τ ρ j)

def Bblock (N : ℕ) (τ ρ : ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Iblock N τ ρ j) ×ˢ (Jblock N τ ρ j)

lemma blockStart_pos {N : ℕ} (hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    0 < blockStart N τ ρ j := by
  unfold blockStart
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

lemma blockStart_succ (N : ℕ) (τ ρ : ℝ) (j : ℕ) :
    blockStart N τ ρ (j + 1) = ρ * blockStart N τ ρ j := by
  unfold blockStart
  rw [pow_succ']
  ring

lemma blockStart_mono {N : ℕ} (_hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 ≤ ρ) {a b : ℕ} (hab : a ≤ b) :
    blockStart N τ ρ a ≤ blockStart N τ ρ b := by
  unfold blockStart
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
  have hNpow : 0 ≤ (N : ℝ) ^ τ := Real.rpow_nonneg hN0 τ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hab) hNpow

lemma blockStart_ge_rpow {N : ℕ} (hN : 1 ≤ N) {τ ρ : ℝ} (hρ : 1 ≤ ρ) (j : ℕ) :
    (N : ℝ) ^ τ ≤ blockStart N τ ρ j := by
  simpa [blockStart] using blockStart_mono hN hρ (Nat.zero_le j)

lemma blockStart_numBlocks_gt_sqrt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ} (hρ : 1 < ρ) :
    Real.sqrt (N : ℝ) < blockStart N τ ρ (numBlocks N τ ρ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hρ0 : 0 < ρ := by linarith
  have hM : ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ < (numBlocks N τ ρ : ℝ) := by
    unfold numBlocks
    exact_mod_cast Nat.lt_floor_add_one (((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ)
  have hmul : (1 / 2 - τ) * Real.log (N : ℝ) < (numBlocks N τ ρ : ℝ) * Real.log ρ :=
    (div_lt_iff₀ hlogρ).mp hM
  have hadd : (1 / 2 : ℝ) * Real.log (N : ℝ) <
      τ * Real.log (N : ℝ) + (numBlocks N τ ρ : ℝ) * Real.log ρ := by linarith
  have hexp := Real.exp_lt_exp.mpr hadd
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, mul_comm]
  have hblk : blockStart N τ ρ (numBlocks N τ ρ) =
      Real.exp (τ * Real.log (N : ℝ) + (numBlocks N τ ρ : ℝ) * Real.log ρ) := by
    unfold blockStart
    rw [Real.exp_add, Real.rpow_def_of_pos hN0, mul_comm τ _, ← Real.rpow_natCast ρ,
      Real.rpow_def_of_pos hρ0, mul_comm (numBlocks N τ ρ : ℝ) _]
  rw [hsqrt, hblk]
  exact hexp

lemma blockStart_pred_numBlocks_le_sqrt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ}
    (hτ1 : τ < 1 / 2) (hρ : 1 < ρ) :
    blockStart N τ ρ (numBlocks N τ ρ - 1) ≤ Real.sqrt (N : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hρ0 : 0 < ρ := by linarith
  have hnum_nn : 0 ≤ ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ := by
    have : 0 ≤ 1 / 2 - τ := by linarith
    positivity
  have hfloor : ((numBlocks N τ ρ - 1 : ℕ) : ℝ) ≤
      ((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ := by
    have heq : numBlocks N τ ρ - 1 = ⌊((1 / 2 - τ) * Real.log (N : ℝ)) / Real.log ρ⌋₊ := by
      unfold numBlocks; omega
    rw [heq]
    exact Nat.floor_le hnum_nn
  have hmul : ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ ≤ (1 / 2 - τ) * Real.log (N : ℝ) :=
    (le_div_iff₀ hlogρ).mp hfloor
  have hadd : τ * Real.log (N : ℝ) + ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ ≤
      (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hexp := Real.exp_le_exp.mpr hadd
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, mul_comm]
  have hblk : blockStart N τ ρ (numBlocks N τ ρ - 1) =
      Real.exp (τ * Real.log (N : ℝ) + ((numBlocks N τ ρ - 1 : ℕ) : ℝ) * Real.log ρ) := by
    unfold blockStart
    rw [Real.exp_add, Real.rpow_def_of_pos hN0, mul_comm τ _, ← Real.rpow_natCast ρ,
      Real.rpow_def_of_pos hρ0, mul_comm ((numBlocks N τ ρ - 1 : ℕ) : ℝ) _]
  rw [hsqrt, hblk]
  exact hexp

lemma blockStart_lt_sqrt_of_lt {N : ℕ} (hN : 2 ≤ N) {τ ρ : ℝ} (hτ1 : τ < 1 / 2)
    (hρ : 1 < ρ) {j : ℕ} (hj : j < numBlocks N τ ρ) :
    blockStart N τ ρ j ≤ Real.sqrt (N : ℝ) :=
  (blockStart_mono (by omega) hρ.le (Nat.le_pred_of_lt hj)).trans
    (blockStart_pred_numBlocks_le_sqrt hN hτ1 hρ)

lemma exists_block_of_r {N : ℕ} (hN : 2 ≤ N) {τ ρ r : ℝ} (hρ : 1 < ρ)
    (hr1 : (N : ℝ) ^ τ ≤ r) (hr2 : r < Real.sqrt (N : ℝ)) :
    ∃ j < numBlocks N τ ρ, blockStart N τ ρ j ≤ r ∧ r < ρ * blockStart N τ ρ j := by
  let P : ℕ → Prop := fun m => r < blockStart N τ ρ (m + 1)
  have hex : ∃ m, P m := by
    refine ⟨numBlocks N τ ρ - 1, ?_⟩
    have hm1 : (numBlocks N τ ρ - 1) + 1 = numBlocks N τ ρ := by
      unfold numBlocks; omega
    dsimp [P]
    rw [hm1]
    exact hr2.trans (blockStart_numBlocks_gt_sqrt hN hρ)
  classical
  let j := Nat.find hex
  have hj_spec : r < blockStart N τ ρ (j + 1) := Nat.find_spec hex
  have hj_le : j ≤ numBlocks N τ ρ - 1 := Nat.find_min' hex (by
    have hm1 : (numBlocks N τ ρ - 1) + 1 = numBlocks N τ ρ := by
      unfold numBlocks; omega
    dsimp [P]
    rw [hm1]
    exact hr2.trans (blockStart_numBlocks_gt_sqrt hN hρ))
  have hj_lt : j < numBlocks N τ ρ := by
    have hpos : 0 < numBlocks N τ ρ := by unfold numBlocks; omega
    omega
  refine ⟨j, hj_lt, ?_, by rwa [← blockStart_succ]⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rw [hj0]
    simpa [blockStart] using hr1
  · have hj1 : j - 1 < j := Nat.sub_lt hjpos Nat.one_pos
    have hnot : ¬ r < blockStart N τ ρ ((j - 1) + 1) := Nat.find_min hex hj1
    have heq : (j - 1) + 1 = j := Nat.sub_add_cancel hjpos
    rw [heq] at hnot
    exact not_lt.mp hnot

lemma primeCharacterPrefix_one (x : ℝ) :
    OAI.LargePrimeGaps.primeCharacterPrefix x (1 : DirichletCharacter ℂ 1) =
      ((Chebyshev.psi x : ℝ) : ℂ) := by
  unfold OAI.LargePrimeGaps.primeCharacterPrefix Chebyshev.psi
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn1 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [hn1, map_one, one_mul]

lemma log_le_c_mul_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy0
  rw [Real.log_rpow hx0] at hlog
  linarith

lemma theta_sub_id_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 4 < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨M, hM, x₀, _, hx₀⟩ := OAI.LargePrimeGaps.siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨M + 1, by linarith, max x₀ (max (Real.exp 2) (1024 ^ 8 : ℝ)), ?_, ?_⟩
  · have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (3 : ℝ) ≤ 1 + 2 + 2 ^ 2 / 2 := by norm_num
      have h2 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    exact lt_of_lt_of_le hexp2 (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro x hx
    have hx_sw : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_exp : Real.exp 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx_1024 : (1024 : ℝ) ^ 8 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hx1 : (1 : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    have hlog2 : (2 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hx_exp
    have hlog_pos : 0 < Real.log x := by linarith
    have hd1 : (1 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by simpa using (show (1 : ℝ) ≤ Real.log x by linarith)
    have hsw := hx₀ x hx_sw 1 Nat.one_pos hd1 (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one
    have herr_eq : OAI.LargePrimeGaps.primeCharacterError x (1 : DirichletCharacter ℂ 1) =
        ((Chebyshev.psi x - x : ℝ) : ℂ) := by
      unfold OAI.LargePrimeGaps.primeCharacterError
      rw [primeCharacterPrefix_one]
      simp only [ite_true]
      push_cast
      ring
    rw [herr_eq, Complex.norm_real, Real.norm_eq_abs] at hsw
    have hsw' : |Chebyshev.psi x - x| ≤ M * x / (Real.log x) ^ 2 := by
      have hrpow : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
      rw [hrpow, ← div_eq_mul_inv] at hsw
      exact hsw
    have hpt : |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
      Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
    have hlog_pow3 : (Real.log x) ^ 3 ≤ 512 * x ^ (3 / 8 : ℝ) := by
      have h1 := log_le_c_mul_rpow_eighth hx1
      have h2 : (Real.log x) ^ 3 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le h1 3
      have h3 : (x ^ (1 / 8 : ℝ)) ^ 3 = x ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith [show (8 * x ^ (1 / 8 : ℝ)) ^ 3 = 512 * (x ^ (1 / 8 : ℝ)) ^ 3 by ring]
    have h1024_rpow : (1024 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
      have h0 := Real.rpow_le_rpow (by positivity) hx_1024 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (1024 : ℝ) 8, ← Real.rpow_mul (by positivity)] at h0
      norm_num at h0
      exact h0
    have hsqrt_log3 : 2 * Real.sqrt x * (Real.log x) ^ 3 ≤ x := by
      have hx0 : 0 ≤ x := by linarith
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have h78 : x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ) = x ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      have h88 : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      calc 2 * Real.sqrt x * (Real.log x) ^ 3
          ≤ 2 * Real.sqrt x * (512 * x ^ (3 / 8 : ℝ)) := by gcongr
        _ = 1024 * (x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) := by rw [hsqrt_eq]; ring
        _ = 1024 * x ^ (7 / 8 : ℝ) := by rw [h78]
        _ ≤ x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) := by gcongr
        _ = x := by rw [mul_comm, h88]
    have hpt_div : 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 2)]
      linarith [show 2 * Real.sqrt x * Real.log x * (Real.log x) ^ 2 =
        2 * Real.sqrt x * (Real.log x) ^ 3 by ring]
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by ring_nf
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ M * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add hsw' (hpt.trans hpt_div)
      _ = (M + 1) * x / (Real.log x) ^ 2 := by ring

lemma log_le_two_sqrt {L : ℝ} (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h := Real.log_le_sub_one_of_pos hs
  have hsq : Real.log L = 2 * Real.log (Real.sqrt L) := by
    conv_lhs => rw [← Real.sq_sqrt hL.le]
    rw [Real.log_pow]
    ring
  linarith

lemma prime_count_le_of_theta {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + δ) * x / Real.log x := by
  let δ' := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  let L₀ : ℝ := max 100 (max ((16 / δ') ^ 2) (max (10 / δ') (10 * C / δ')))
  refine ⟨max x₀ (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx
  have hx_0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp L₀ ≤ x := (le_max_right _ _).trans hx
  have hL0_pos : (0 : ℝ) < L₀ := by
    have : (100 : ℝ) ≤ L₀ := le_max_left _ _
    linarith
  have hL_ge : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hx_exp
  have hL_100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have hL_sq : (16 / δ') ^ 2 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_10δ : 10 / δ' ≤ Real.log x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have hL_C : 10 * C / δ' ≤ Real.log x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  let y : ℝ := x / (Real.log x) ^ 2
  have hy_pos : 0 < y := by positivity
  have hlog_y : Real.log y = Real.log x - 2 * Real.log (Real.log x) := by
    dsimp [y]
    rw [Real.log_div hx_pos.ne' (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
    ring
  have hsqrtL : 16 / δ' ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / δ')]
    exact Real.sqrt_le_sqrt hL_sq
  have h2logL : 2 * Real.log (Real.log x) ≤ (δ' / 4) * Real.log x := by
    have h1 := log_le_two_sqrt hL_pos
    have hs_nn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    have h2 : (16 / δ') * Real.sqrt (Real.log x) ≤ (Real.sqrt (Real.log x)) ^ 2 := by
      nlinarith [hs_nn]
    rw [Real.sq_sqrt hL_pos.le] at h2
    have h3 : 4 * Real.sqrt (Real.log x) ≤ (δ' / 4) * Real.log x := by
      have : (0 : ℝ) < δ' / 4 := by linarith
      calc 4 * Real.sqrt (Real.log x)
          = (δ' / 4) * ((16 / δ') * Real.sqrt (Real.log x)) := by field_simp [hδ'0.ne']; ring
        _ ≤ (δ' / 4) * Real.log x := mul_le_mul_of_nonneg_left h2 this.le
    linarith
  have hlog_y_lb : (1 - δ' / 4) * Real.log x ≤ Real.log y := by linarith
  have h1d4_pos : 0 < 1 - δ' / 4 := by linarith
  have hlog_y_pos : 0 < Real.log y := lt_of_lt_of_le (mul_pos h1d4_pos hL_pos) hlog_y_lb
  have hθx : Chebyshev.theta x ≤ x * (1 + C / (Real.log x) ^ 2) := by
    have h := (abs_le.mp (hθ x hx_0)).2
    linarith [show x * (1 + C / (Real.log x) ^ 2) = x + C * x / (Real.log x) ^ 2 by ring]
  let P_all := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let P_lo := P_all.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let P_hi := P_all.filter (fun p : ℕ => y < (p : ℝ))
  have hcard_split : P_all.card = P_lo.card + P_hi.card := by
    have hnot : P_all.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) = P_hi := by
      ext p; simp [P_hi, Finset.mem_filter, not_le]
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := P_all) (p := fun p : ℕ => (p : ℝ) ≤ y)).symm
  have hlo_le : (P_lo.card : ℝ) ≤ y := by
    have hsub : P_lo ⊆ Finset.Ioc 0 ⌊y⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1.1).1).1
      exact Finset.mem_Ioc.mpr ⟨hp0, Nat.le_floor hp1.2⟩
    calc (P_lo.card : ℝ) ≤ ((Finset.Ioc 0 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Ioc]
      _ ≤ y := Nat.floor_le hy_pos.le
  have hhi_le : (P_hi.card : ℝ) * Real.log y ≤ Chebyshev.theta x := by
    calc (P_hi.card : ℝ) * Real.log y
        = ∑ _ ∈ P_hi, Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log hy_pos (Finset.mem_filter.mp hp).2.le
      _ ≤ ∑ p ∈ P_all, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      _ = Chebyshev.theta x := rfl
  have hhi_div : (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y :=
    (le_div_iff₀ hlog_y_pos).mpr hhi_le
  have hhi_bound : (P_hi.card : ℝ) ≤ (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
    have hdiv : Chebyshev.theta x / Real.log y ≤
        (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) :=
      div_le_div₀ (by positivity) hθx (mul_pos h1d4_pos hL_pos) hlog_y_lb
    calc (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y := hhi_div
      _ ≤ (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) := hdiv
      _ = (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
          field_simp [hL_pos.ne', h1d4_pos.ne']
  have hcoeff1 : (1 : ℝ) / Real.log x ≤ δ' / 10 := by
    rw [div_le_iff₀ hL_pos]
    have : 10 / δ' * δ' ≤ Real.log x * δ' := mul_le_mul_of_nonneg_right hL_10δ hδ'0.le
    rw [div_mul_cancel₀ _ hδ'0.ne'] at this
    linarith
  have hcoeff2 : C / (Real.log x) ^ 2 ≤ δ' / 100 := by
    have h1 : C ≤ (δ' / 10) * Real.log x := by
      have := mul_le_mul_of_nonneg_right hL_C hδ'0.le
      rw [div_mul_cancel₀ _ hδ'0.ne'] at this
      linarith
    have h2 : C ≤ (δ' / 100) * (Real.log x) ^ 2 := by
      have : (δ' / 10) * Real.log x ≤ (δ' / 100) * (Real.log x) * Real.log x := by
        nlinarith [hδ'0, hL_100]
      nlinarith [sq (Real.log x)]
    exact (div_le_iff₀ (pow_pos hL_pos 2)).mpr h2
  have hcoeff3 : (1 : ℝ) / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ := by
    have hnum : 1 + C / (Real.log x) ^ 2 ≤ 1 + δ' / 100 := by linarith
    have hdiv : (1 + δ' / 100) ≤ (1 + δ' / 2) * (1 - δ' / 4) := by nlinarith [sq_nonneg δ', hδ'1]
    have hdiv2 : (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ' / 2 :=
      (div_le_iff₀ h1d4_pos).mpr (hnum.trans hdiv)
    have hδ'le : δ' ≤ δ := min_le_left _ _
    linarith
  calc ((P_all.card : ℝ))
      = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hcard_split
    _ ≤ y + (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
        exact add_le_add hlo_le hhi_bound
    _ = (x / Real.log x) * (1 / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
        dsimp [y]; ring
    _ ≤ (x / Real.log x) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hcoeff3 (div_nonneg hx_pos.le hL_pos.le)
    _ = (1 + δ) * x / Real.log x := by ring

lemma Jblock_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ (N j : ℕ) (τ ρ : ℝ),
      1 ≤ N → 1 < ρ → x₁ ≤ (N : ℝ) / blockStart N τ ρ j →
      ((Jblock N τ ρ j).card : ℝ) ≤
        (1 + δ) * ((N : ℝ) / blockStart N τ ρ j) / Real.log ((N : ℝ) / blockStart N τ ρ j) := by
  obtain ⟨x₁, hx₁, hbound⟩ := prime_count_le_of_theta hC hx₀ hθ hδ
  refine ⟨x₁, hx₁, fun N j τ ρ hN hρ hxj => ?_⟩
  let x : ℝ := (N : ℝ) / blockStart N τ ρ j
  have hsub : Jblock N τ ρ j ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro q hq
    have hqf := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqf.2.1.pos, Nat.le_floor hqf.2.2.2⟩, hqf.2.1⟩
  have hcard : ((Jblock N τ ρ j).card : ℝ) ≤
      (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hbound x hxj)

lemma Iblock_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ a₁ : ℝ, x₀ ≤ a₁ ∧ ∀ (ρ : ℝ), 1 < ρ → ρ ≤ 2 →
      ∃ a₂ : ℝ, a₁ ≤ a₂ ∧ ∀ (N j : ℕ) (τ : ℝ),
        1 ≤ N → a₂ ≤ blockStart N τ ρ j →
        ((Iblock N τ ρ j).card : ℝ) ≤
          (1 + δ) * (ρ - 1) * blockStart N τ ρ j / Real.log (blockStart N τ ρ j) := by
  refine ⟨max x₀ (Real.exp 4), le_max_left _ _, fun ρ hρ1 hρ2 => ?_⟩
  let γ : ℝ := ρ - 1
  have hγ : 0 < γ := by linarith
  let L₁ : ℝ := max 10 (max (12 * C / (δ * γ)) (Real.sqrt (16 / (δ * γ))))
  let a₂ : ℝ := max x₀ (max (Real.exp L₁) ((16 / (δ * γ)) ^ 2))
  refine ⟨a₂, ?_, fun N j τ hN ha => ?_⟩
  · have h10 : (4 : ℝ) ≤ L₁ := le_trans (by norm_num) (le_max_left _ _)
    exact max_le_max_left x₀ ((Real.exp_le_exp.mpr h10).trans (le_max_left _ _))
  · let a : ℝ := blockStart N τ ρ j
    let b : ℝ := ρ * a
    have ha_x0 : x₀ ≤ a := (le_max_left _ _).trans ha
    have ha_exp : Real.exp L₁ ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have ha_sq : (16 / (δ * γ)) ^ 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have ha_gt4 : 4 < a := lt_of_lt_of_le hx₀ ha_x0
    have hb_x0 : x₀ ≤ b := ha_x0.trans (le_mul_of_one_le_left (by linarith) hρ1.le)
    have hL_ge : L₁ ≤ Real.log a := by
      rw [← Real.log_exp L₁]
      exact Real.log_le_log (Real.exp_pos L₁) ha_exp
    have hL_10 : (10 : ℝ) ≤ Real.log a := (le_max_left _ _).trans hL_ge
    have hL_pos : 0 < Real.log a := by linarith
    have hlog_le : Real.log a ≤ Real.log b :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hρ1.le)
    have hL_C : 12 * C / (δ * γ) ≤ Real.log a :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    have hsub_card : (Iblock N τ ρ j).card ≤
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card + 1 := by
      let S1 := (Iblock N τ ρ j).filter (fun r => r ≤ ⌊a⌋₊)
      let S2 := (Iblock N τ ρ j).filter (fun r => ⌊a⌋₊ < r)
      have hs : (Iblock N τ ρ j).card = S1.card + S2.card := by
        have hnot : (Iblock N τ ρ j).filter (fun r : ℕ => ¬ r ≤ ⌊a⌋₊) = S2 := by
          ext r; simp [S2, Finset.mem_filter, not_le]
        rw [← hnot]
        exact (Finset.card_filter_add_card_filter_not (s := Iblock N τ ρ j) (p := fun r : ℕ => r ≤ ⌊a⌋₊)).symm
      have hS1 : S1.card ≤ 1 := by
        have hsub1 : S1 ⊆ {⌊a⌋₊} := by
          intro r hr
          have hr1 := Finset.mem_filter.mp hr
          have hra : a ≤ (r : ℝ) := (Finset.mem_filter.mp hr1.1).2.2.1
          have hrfl : ⌊a⌋₊ ≤ r := Nat.floor_le_of_le hra
          exact Finset.mem_singleton.mpr (by omega)
        simpa using Finset.card_le_card hsub1
      have hS2 : S2.card ≤ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro r hr
        have hr1 := Finset.mem_filter.mp hr
        have hrf := Finset.mem_filter.mp hr1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr1.2, Nat.le_floor hrf.2.2.2.le⟩, hrf.2.1⟩
      omega
    have htheta_diff : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
        Chebyshev.theta b - Chebyshev.theta a := by
      have hIoc_sub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
        Finset.Ioc_subset_Ioc_right (Nat.floor_mono (le_mul_of_one_le_left (by linarith) hρ1.le))
      have hsum_split : Chebyshev.theta b =
          Chebyshev.theta a + ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        unfold Chebyshev.theta
        have hpart : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
            ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono (le_mul_of_one_le_left (by linarith) hρ1.le)
          constructor
          · rintro ⟨⟨hp0, hpb⟩, hp⟩
            by_cases hpa : p ≤ ⌊a⌋₊
            · left; exact ⟨⟨hp0, hpa⟩, hp⟩
            · right; exact ⟨⟨not_le.mp hpa, hpb⟩, hp⟩
          · rintro (⟨⟨hp0, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
            · exact ⟨⟨hp0, hpa.trans hfl⟩, hp⟩
            · exact ⟨⟨by omega, hpb⟩, hp⟩
        have hdisj : Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime)
            ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        rw [hpart, Finset.sum_union hdisj]
      rw [hsum_split]
      have hle_sum : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
          ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hp_gt : ⌊a⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_a : a < (p : ℝ) := (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hp_gt)
        exact Real.log_le_log (by linarith) hp_a.le
      linarith
    have hθa : a - C * a / (Real.log a) ^ 2 ≤ Chebyshev.theta a := by
      have h := (abs_le.mp (hθ a ha_x0)).1
      linarith
    have hθb : Chebyshev.theta b ≤ b + C * b / (Real.log b) ^ 2 := by
      have h := (abs_le.mp (hθ b hb_x0)).2
      linarith
    have hθ_err : Chebyshev.theta b - Chebyshev.theta a ≤
        γ * a + 3 * C * a / (Real.log a) ^ 2 := by
      have hb2a : b ≤ 2 * a := by
        dsimp [b]
        nlinarith [hρ2, show 0 ≤ a by linarith]
      have hdivb : C * b / (Real.log b) ^ 2 ≤ C * (2 * a) / (Real.log a) ^ 2 := by
        apply div_le_div₀ (by positivity) (by gcongr) (pow_pos hL_pos 2)
        exact pow_le_pow_left₀ hL_pos.le hlog_le 2
      have hba : b - a = γ * a := by dsimp [b, γ]; ring
      have hsum_err : C * (2 * a) / (Real.log a) ^ 2 + C * a / (Real.log a) ^ 2 =
          3 * C * a / (Real.log a) ^ 2 := by ring
      linarith
    have h3C : 3 * C / Real.log a ≤ (δ / 2) * γ := by
      have h1 : 12 * C ≤ (δ * γ) * Real.log a := by
        have hmul := mul_le_mul_of_nonneg_right hL_C (by positivity : 0 ≤ δ * γ)
        rw [div_mul_cancel₀ _ (mul_ne_zero hδ.ne' hγ.ne')] at hmul
        linarith
      have h2 : 3 * C ≤ (δ / 2 * γ) * Real.log a := by linarith
      exact (div_le_iff₀ hL_pos).mpr h2
    have hone : Real.log a ≤ (δ / 2) * γ * a := by
      have hsqrt_a : 16 / (δ * γ) ≤ Real.sqrt a := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / (δ * γ))]
        exact Real.sqrt_le_sqrt ha_sq
      have hlog_a : Real.log a ≤ 2 * Real.sqrt a := log_le_two_sqrt (by linarith)
      have h2 : (16 / (δ * γ)) * Real.sqrt a ≤ (Real.sqrt a) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by linarith)] at h2
      have h3 : 2 * Real.sqrt a ≤ (δ / 2 * γ) * a := by
        have : (0 : ℝ) < δ * γ := by positivity
        calc 2 * Real.sqrt a
            = (δ * γ / 8) * ((16 / (δ * γ)) * Real.sqrt a) := by
              field_simp [this.ne']; ring
          _ ≤ (δ * γ / 8) * a := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (δ / 2 * γ) * a := by nlinarith [show 0 ≤ δ * γ * a by positivity]
      linarith
    have hcard_R : ((Iblock N τ ρ j).card : ℝ) ≤
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card + 1 := by exact_mod_cast hsub_card
    have hcard_mul : ((Iblock N τ ρ j).card : ℝ) * Real.log a ≤
        (1 + δ) * γ * a := by
      calc ((Iblock N τ ρ j).card : ℝ) * Real.log a
          ≤ ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) + 1) * Real.log a := by
            gcongr
        _ = ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a + Real.log a := by
            ring
        _ ≤ (γ * a + 3 * C * a / (Real.log a) ^ 2) + (δ / 2) * γ * a := by
            exact add_le_add (htheta_diff.trans hθ_err) hone
        _ = γ * a + (3 * C / Real.log a) * (a / Real.log a) + (δ / 2) * γ * a := by
            field_simp [hL_pos.ne']
        _ ≤ γ * a + ((δ / 2) * γ) * a + (δ / 2) * γ * a := by
            have ha_div : a / Real.log a ≤ a := by
              exact div_le_self (by linarith) (by linarith)
            gcongr
        _ = (1 + δ) * γ * a := by ring
    exact (le_div_iff₀ hL_pos).mpr hcard_mul

lemma diff_div_le_log_ratio_diff {L a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ L / 2) :
    (b - a) / (b * (L - b)) ≤
      (L⁻¹ * Real.log (b / (L - b))) - (L⁻¹ * Real.log (a / (L - a))) := by
  let F : ℝ → ℝ := fun t => L⁻¹ * Real.log (t / (L - t))
  have hL : 0 < L := by linarith
  have hF_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt F (1 / (t * (L - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hLt : 0 < L - t := by linarith [ht.2, hb]
    have hquot : HasDerivAt (fun x => x / (L - x))
        ((1 * (L - t) - t * (0 - 1)) / (L - t) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_const t L).sub (hasDerivAt_id t)) hLt.ne'
    have hquot' : HasDerivAt (fun x => x / (L - x)) (L / (L - t) ^ 2) t := by
      convert hquot using 1; ring
    have hlog : HasDerivAt (Real.log ∘ fun x => x / (L - x))
        ((t / (L - t))⁻¹ * (L / (L - t) ^ 2)) t :=
      (Real.hasDerivAt_log (div_pos ht0 hLt).ne').comp t hquot'
    have hlog' : HasDerivAt (fun x => Real.log (x / (L - x)))
        ((t / (L - t))⁻¹ * (L / (L - t) ^ 2)) t := hlog
    have hmul := (hlog'.const_mul L⁻¹)
    convert hmul using 1
    field_simp [ht0.ne', hLt.ne', hL.ne']
  have hcont : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * (L - t))) hab hcont
    (fun t ht => hF_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc0 : 0 < c := ha.trans hc.1
  have hLc : 0 < L - c := by linarith [hc.2, hb]
  have hLb : 0 < L - b := by linarith [hb]
  have hprod_le : c * (L - c) ≤ b * (L - b) := by
    have hsub : b * (L - b) - c * (L - c) = (b - c) * (L - b - c) := by ring
    have h1 : 0 ≤ b - c := by linarith [hc.2]
    have h2 : 0 ≤ L - b - c := by linarith [hc.2, hb]
    linarith [mul_nonneg h1 h2]
  have hinv_le : 1 / (b * (L - b)) ≤ 1 / (c * (L - c)) :=
    one_div_le_one_div_of_le (mul_pos hc0 hLc) hprod_le
  have hba_pos : 0 < b - a := by linarith
  calc (b - a) / (b * (L - b))
      = (1 / (b * (L - b))) * (b - a) := by ring
    _ ≤ (1 / (c * (L - c))) * (b - a) := mul_le_mul_of_nonneg_right hinv_le hba_pos.le
    _ = ((F b - F a) / (b - a)) * (b - a) := by rw [← hslope]
    _ = F b - F a := div_mul_cancel₀ _ hba_pos.ne'

lemma Bblock_sum_card_le {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) {τ ρ : ℝ} (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ∑ j ∈ Finset.range (numBlocks N τ ρ), ((Bblock N τ ρ j).card : ℝ) ≤
        (1 + δ) ^ 3 * ρ * ((N : ℝ) / Real.log (N : ℝ)) * Real.log ((1 - τ) / τ) := by
  obtain ⟨xJ, hxJ, hJ⟩ := Jblock_card_le hC hx₀ hθ hδ
  obtain ⟨a₁, _, hI_fn⟩ := Iblock_card_le hC hx₀ hθ hδ
  obtain ⟨aI, _, hI⟩ := hI_fn ρ hρ1 hρ2
  have hlog_ratio_pos : 0 < Real.log ((1 - τ) / τ) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  let T : ℝ := max (max xJ aI) (Real.exp 4)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) (le_max_right _ _)
  let L_j0 : ℝ := Real.log ρ / (τ * (1 - τ) * δ * Real.log ((1 - τ) / τ))
  let N_real : ℝ := max (T ^ (1 / τ)) (max (Real.exp L_j0) (Real.exp 4))
  refine ⟨Nat.ceil N_real + 2, by omega, fun N hN => ?_⟩
  have hN_ge : N_real ≤ (N : ℝ) := (Nat.le_ceil N_real).trans (by exact_mod_cast (by omega : Nat.ceil N_real ≤ N))
  have hN_T : T ^ (1 / τ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_L0 : Real.exp L_j0 ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_e4 : Real.exp 4 ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_pow_T : T ≤ (N : ℝ) ^ τ := by
    have := Real.rpow_le_rpow (by positivity) hN_T (by linarith : 0 ≤ τ)
    rwa [← Real.rpow_mul hT_pos.le, one_div_mul_cancel (by linarith : τ ≠ 0), Real.rpow_one] at this
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_j0 : L_j0 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp L_j0]
    exact Real.log_le_log (Real.exp_pos L_j0) hN_L0
  have hterm_j : ∀ j ∈ Finset.range (numBlocks N τ ρ),
      ((Bblock N τ ρ j).card : ℝ) ≤
        (1 + δ) ^ 2 * ρ * (N : ℝ) *
          (Real.log ρ / (Real.log (blockStart N τ ρ j) *
            (Real.log (N : ℝ) - Real.log (blockStart N τ ρ j)))) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    let a := blockStart N τ ρ j
    have ha_ge : (N : ℝ) ^ τ ≤ a := blockStart_ge_rpow (by omega) hρ1.le j
    have ha_le_sqrt : a ≤ Real.sqrt (N : ℝ) := blockStart_lt_sqrt_of_lt hN2 hτ1 hρ1 hj_lt
    have ha_pos : 0 < a := blockStart_pos (by omega) hρ1 j
    have ha_I : aI ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans (hN_pow_T.trans ha_ge)
    have hNa_ge : (N : ℝ) ^ τ ≤ (N : ℝ) / a := by
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.sqrt (N : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hN_pos), Real.mul_self_sqrt hN_pos.le]
      have ha_div : Real.sqrt (N : ℝ) ≤ (N : ℝ) / a :=
        hsqrt_le.trans (div_le_div_of_nonneg_left hN_pos.le ha_pos ha_le_sqrt)
      have htau_le : (N : ℝ) ^ τ ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      exact htau_le.trans ha_div
    have hNa_J : xJ ≤ (N : ℝ) / a :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hN_pow_T.trans hNa_ge)
    have hI_j := hI N j τ (by omega) ha_I
    have hJ_j := hJ N j τ ρ (by omega) hρ1 hNa_J
    have ha_gt1 : 1 < a := by
      have he4 : Real.exp 4 ≤ a := (le_max_right _ _).trans (hN_pow_T.trans ha_ge)
      have : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hNa_gt1 : 1 < (N : ℝ) / a := by
      have he4 : Real.exp 4 ≤ (N : ℝ) / a := (le_max_right _ _).trans (hN_pow_T.trans hNa_ge)
      have : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hlog_a_pos : 0 < Real.log a := Real.log_pos ha_gt1
    have hlog_Na_pos : 0 < Real.log ((N : ℝ) / a) := Real.log_pos hNa_gt1
    have hlog_Na_eq : Real.log ((N : ℝ) / a) = Real.log (N : ℝ) - Real.log a :=
      Real.log_div hN_pos.ne' ha_pos.ne'
    have hρ_log : ρ - 1 ≤ ρ * Real.log ρ := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < ρ)
      have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ρ)
      rwa [mul_sub, mul_one, mul_inv_cancel₀ (by linarith : ρ ≠ 0)] at hmul
    have hcard_mul : ((Bblock N τ ρ j).card : ℝ) =
        ((Iblock N τ ρ j).card : ℝ) * ((Jblock N τ ρ j).card : ℝ) := by
      unfold Bblock
      rw [Finset.card_product, Nat.cast_mul]
    rw [hcard_mul]
    calc ((Iblock N τ ρ j).card : ℝ) * ((Jblock N τ ρ j).card : ℝ)
        ≤ ((1 + δ) * (ρ - 1) * a / Real.log a) *
            ((1 + δ) * ((N : ℝ) / a) / Real.log ((N : ℝ) / a)) :=
          mul_le_mul hI_j hJ_j (Nat.cast_nonneg _) (by positivity)
      _ = (1 + δ) ^ 2 * (ρ - 1) * (N : ℝ) / (Real.log a * (Real.log (N : ℝ) - Real.log a)) := by
          rw [hlog_Na_eq]
          have hlog_diff_ne : Real.log (N : ℝ) - Real.log a ≠ 0 := by linarith [hlog_Na_eq, hlog_Na_pos]
          field_simp [ha_pos.ne', hlog_a_pos.ne', hlog_diff_ne]
      _ ≤ (1 + δ) ^ 2 * (ρ * Real.log ρ) * (N : ℝ) /
            (Real.log a * (Real.log (N : ℝ) - Real.log a)) := by
          have hlog_diff_pos : 0 < Real.log (N : ℝ) - Real.log a := by linarith [hlog_Na_eq, hlog_Na_pos]
          have hmul_pos : 0 ≤ Real.log a * (Real.log (N : ℝ) - Real.log a) :=
            mul_nonneg hlog_a_pos.le hlog_diff_pos.le
          gcongr
      _ = (1 + δ) ^ 2 * ρ * (N : ℝ) *
            (Real.log ρ / (Real.log a * (Real.log (N : ℝ) - Real.log a))) := by ring
  let t : ℕ → ℝ := fun j => Real.log (blockStart N τ ρ j)
  have ht_eq : ∀ j : ℕ, t j = τ * Real.log (N : ℝ) + (j : ℝ) * Real.log ρ := by
    intro j
    unfold t blockStart
    rw [Real.log_mul (Real.rpow_pos_of_pos hN_pos τ).ne' (pow_pos (by linarith) j).ne',
      Real.log_rpow hN_pos, Real.log_pow]
  let M := numBlocks N τ ρ
  have hM_pos : 0 < M := by unfold M numBlocks; omega
  have hsum_split : ∑ j ∈ Finset.range M,
        (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) =
      (Real.log ρ / (t 0 * (Real.log (N : ℝ) - t 0))) +
        ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
    have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr hM_pos
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  let F : ℝ → ℝ := fun u => (Real.log (N : ℝ))⁻¹ * Real.log (u / (Real.log (N : ℝ) - u))
  have ht_pos : ∀ j : ℕ, 0 < t j := by
    intro j
    rw [ht_eq j]
    have hlogρ : 0 ≤ Real.log ρ := (Real.log_pos hρ1).le
    have : 0 < τ * Real.log (N : ℝ) := mul_pos (by linarith) hL_pos
    linarith [mul_nonneg (Nat.cast_nonneg j) hlogρ]
  have ht_half : ∀ j < M, t j ≤ Real.log (N : ℝ) / 2 := by
    intro j hj
    have hle := blockStart_lt_sqrt_of_lt hN2 hτ1 hρ1 hj
    have hlog_le := Real.log_le_log (blockStart_pos (by omega) hρ1 j) hle
    rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos] at hlog_le
    change t j ≤ Real.log (N : ℝ) / 2
    linarith
  have htail_le : ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
      (Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ) := by
    have hstep : ∀ j ∈ Finset.Ico 1 M,
        Real.log ρ / (t j * (Real.log (N : ℝ) - t j)) ≤ F (t j) - F (t (j - 1)) := by
      intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjM := (Finset.mem_Ico.mp hj).2
      have hdiff : t j - t (j - 1) = Real.log ρ := by
        rw [ht_eq j, ht_eq (j - 1)]
        have hjcast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hj1).symm
        rw [hjcast]; ring
      have hlt : t (j - 1) < t j := by
        linarith [Real.log_pos hρ1]
      rw [← hdiff]
      exact diff_div_le_log_ratio_diff (ht_pos (j - 1)) hlt (ht_half j hjM)
    have hsum1 : ∑ j ∈ Finset.Ico 1 M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
        ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) :=
      Finset.sum_le_sum hstep
    have htele : ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) = F (t (M - 1)) - F (t 0) := by
      have hbij : ∑ j ∈ Finset.Ico 1 M, (F (t j) - F (t (j - 1))) =
          ∑ k ∈ Finset.range (M - 1), (F (t (k + 1)) - F (t k)) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hj).2; omega
        · intro a ha b hb hab; have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1]
      rw [hbij, Finset.sum_range_sub (fun k => F (t k)) (M - 1)]
    have hFM_le : F (t (M - 1)) ≤ 0 := by
      have htM : t (M - 1) ≤ Real.log (N : ℝ) / 2 := ht_half (M - 1) (Nat.sub_lt hM_pos Nat.one_pos)
      have htM_pos : 0 < t (M - 1) := ht_pos (M - 1)
      have hLM_pos : 0 < Real.log (N : ℝ) - t (M - 1) := by linarith
      have hle1 : t (M - 1) / (Real.log (N : ℝ) - t (M - 1)) ≤ 1 := by
        rw [div_le_one hLM_pos]; linarith
      have hlog_le0 : Real.log (t (M - 1) / (Real.log (N : ℝ) - t (M - 1))) ≤ 0 :=
        Real.log_nonpos (div_pos htM_pos hLM_pos).le hle1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL_pos.le) hlog_le0
    have hF0_eq : - F (t 0) = (Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ) := by
      dsimp [F]
      have ht0 : t 0 = τ * Real.log (N : ℝ) := by rw [ht_eq 0]; simp
      rw [ht0]
      have hrat : (τ * Real.log (N : ℝ)) / (Real.log (N : ℝ) - τ * Real.log (N : ℝ)) =
          ((1 - τ) / τ)⁻¹ := by
        field_simp [hL_pos.ne', (by linarith : τ ≠ 0), (by linarith : 1 - τ ≠ 0)]
      rw [hrat, Real.log_inv]
      ring
    linarith
  have hj0_le : Real.log ρ / (t 0 * (Real.log (N : ℝ) - t 0)) ≤
      δ * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) := by
    have ht0 : t 0 = τ * Real.log (N : ℝ) := by rw [ht_eq 0]; simp
    rw [ht0]
    have htau_pos : 0 < τ := by linarith
    have htau1_pos : 0 < 1 - τ := by linarith
    have hL_j0_den : 0 < τ * (1 - τ) * δ * Real.log ((1 - τ) / τ) := by positivity
    have hL_j0_mul : Real.log ρ ≤ (δ * Real.log ((1 - τ) / τ)) * (τ * (1 - τ) * Real.log (N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hL_j0 hL_j0_den.le
      dsimp [L_j0] at hmul
      rw [div_mul_cancel₀ _ hL_j0_den.ne'] at hmul
      linarith
    have hden : 0 < τ * Real.log (N : ℝ) * (Real.log (N : ℝ) - τ * Real.log (N : ℝ)) := by
      have : 0 < Real.log (N : ℝ) - τ * Real.log (N : ℝ) := by
        have := mul_pos htau1_pos hL_pos
        linarith
      positivity
    rw [div_le_iff₀ hden]
    calc Real.log ρ
        ≤ (δ * Real.log ((1 - τ) / τ)) * (τ * (1 - τ) * Real.log (N : ℝ)) := hL_j0_mul
      _ = δ * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) *
            (τ * Real.log (N : ℝ) * (Real.log (N : ℝ) - τ * Real.log (N : ℝ))) := by
          field_simp [hL_pos.ne']
  have hsum_t_le : ∑ j ∈ Finset.range M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) ≤
      (1 + δ) * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ)) := by
    rw [hsum_split]
    linarith
  calc ∑ j ∈ Finset.range M, ((Bblock N τ ρ j).card : ℝ)
      ≤ ∑ j ∈ Finset.range M,
          (1 + δ) ^ 2 * ρ * (N : ℝ) * (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm_j j hj
    _ = (1 + δ) ^ 2 * ρ * (N : ℝ) *
          ∑ j ∈ Finset.range M, (Real.log ρ / (t j * (Real.log (N : ℝ) - t j))) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 + δ) ^ 2 * ρ * (N : ℝ) *
          ((1 + δ) * ((Real.log (N : ℝ))⁻¹ * Real.log ((1 - τ) / τ))) := by
        apply mul_le_mul_of_nonneg_left hsum_t_le (by positivity)
    _ = (1 + δ) ^ 3 * ρ * ((N : ℝ) / Real.log (N : ℝ)) * Real.log ((1 - τ) / τ) := by
        ring

lemma prod_succ_div_eq_add_one (k : ℕ) :
    (∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1))) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]
    push_cast
    ring

lemma div_totient_le_log_add_one {f : ℕ} (hf : 1 ≤ f) :
    (f : ℝ) / (f.totient : ℝ) ≤ (Nat.log 2 f + 1 : ℝ) := by
  rw [totient_div_self_eq_prod f (by omega)]
  let S := f.primeFactors
  let k := S.card
  let e := S.orderIsoOfFin rfl
  have he_pr : ∀ i : Fin k, (e i : ℕ).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).2
  have he_ge : ∀ i : Fin k, i.1 + 2 ≤ (e i : ℕ) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact (he_pr ⟨0, hi⟩).two_le
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_lt hi
      have hlt : (e ⟨m, hm⟩ : ℕ) < (e ⟨m + 1, hi⟩ : ℕ) :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ihm : m + 2 ≤ (e ⟨m, hm⟩ : ℕ) := ih hm
      dsimp only at hlt ⊢
      omega
  have hprod_eq : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) =
      ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := by
    rw [← Finset.prod_coe_sort S (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact (Equiv.prod_comp e.toEquiv (fun x : S => ((x : ℕ) : ℝ) / (((x : ℕ) : ℝ) - 1))).symm
  have hprod_le : (∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1))) ≤
      ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := by
    apply prod_le_prod_nonneg Finset.univ
    · intro i _
      have hi2 : (2 : ℝ) ≤ (e i : ℕ) := by exact_mod_cast (he_pr i).two_le
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      positivity
    · intro i _
      have hge : (i.1 : ℝ) + 2 ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_ge i
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  have h2pow : 2 ^ k ≤ f := by
    calc 2 ^ k = ∏ _ ∈ S, 2 := by simp [k]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ f := Nat.le_of_dvd hf (Nat.prod_primeFactors_dvd f)
  have hk_log : k ≤ Nat.log 2 f := Nat.le_log_of_pow_le Nat.one_lt_two h2pow
  have hk_R : (k : ℝ) + 1 ≤ (Nat.log 2 f : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hk_log 1
  calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)))
      = ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := hprod_eq
    _ ≤ ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := hprod_le
    _ = (k : ℝ) + 1 := prod_succ_div_eq_add_one k
    _ ≤ (Nat.log 2 f + 1 : ℝ) := hk_R

lemma card_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [← Finset.card_powerset d.primeFactors]
  refine Finset.card_bij (fun a _ => a.primeFactors) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hd0)
  · intro a ha b hb hab
    have hasq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree hasq, ← Nat.prod_primeFactors_of_squarefree hbsq, hab]
  · intro T hT
    have hT' := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT' hp)
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hd0⟩, primeFactors_prod_primes T hT_pr⟩
    calc ∏ p ∈ T, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hT'
      _ = d := Nat.prod_primeFactors_of_squarefree hd

lemma harmonic_nonneg (D : ℕ) : 0 ≤ (harmonic D : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact Finset.sum_nonneg (fun k _ => by simp only [Rat.cast_inv, Rat.cast_natCast]; positivity)

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at h

lemma sum_two_pow_omega_div_le (D k : ℕ) :
    ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 D).filter Squarefree →
      ∑ d ∈ S, (((2 ^ k : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤ (harmonic D : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro S hS
    simp only [pow_zero, Nat.cast_one, one_pow, one_div, pow_one]
    calc ∑ d ∈ S, (d : ℝ)⁻¹
        ≤ ∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact hS.trans (Finset.filter_subset _ _)
          · intro _ _ _; positivity
      _ = (harmonic D : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp only [Rat.cast_inv, Rat.cast_natCast]
  | succ k ih =>
    intro S hS
    let T := (Finset.Icc 1 D).filter Squarefree
    have hST : S ⊆ T := hS
    let r : ℕ := 2 ^ k
    have hih : ∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) ≤ (harmonic D : ℝ) ^ r :=
      ih T Subset.rfl
    have hinner : ∀ d ∈ T,
        (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
          ∑ a ∈ d.divisors, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((r : ℝ) ^ (d / a).primeFactors.card / ((d / a : ℕ) : ℝ)) := by
      intro d hd
      have hd_f := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_f.1).1
      have hd_sq : Squarefree d := hd_f.2
      have hterm : ∀ a ∈ d.divisors,
          ((r : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((r : ℝ) ^ (d / a).primeFactors.card / ((d / a : ℕ) : ℝ)) =
          (r : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        intro a ha
        have had : a ∣ d := Nat.dvd_of_mem_divisors ha
        have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have hb_pos : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd1 had) ha_pos
        have hab_eq : a * (d / a) = d := Nat.mul_div_cancel' had
        have hcop : Nat.Coprime a (d / a) := by
          have hsq' := hd_sq
          rw [← hab_eq] at hsq'
          exact Nat.coprime_of_squarefree_mul hsq'
        have hpf : d.primeFactors = a.primeFactors ∪ (d / a).primeFactors := by
          conv_lhs => rw [← hab_eq]
          exact Nat.primeFactors_mul (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt hb_pos)
        have hdisj : Disjoint a.primeFactors (d / a).primeFactors := hcop.disjoint_primeFactors
        have hcard : d.primeFactors.card = a.primeFactors.card + (d / a).primeFactors.card := by
          rw [hpf, Finset.card_union_of_disjoint hdisj]
        have haR : (a : ℝ) ≠ 0 := by positivity
        have hbR : ((d / a : ℕ) : ℝ) ≠ 0 := by positivity
        have hdR : (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by exact_mod_cast hab_eq.symm
        rw [hcard, pow_add, hdR]
        field_simp [haR, hbR]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          card_divisors_of_squarefree hd_sq (by omega), Nat.cast_pow, Nat.cast_ofNat]
      have h2r : (2 : ℝ) ^ (k + 1) = 2 * (r : ℝ) := by
        dsimp [r]; push_cast; ring
      push_cast
      rw [h2r, mul_pow]
      ring
    let P := T.sigma (fun d => d.divisors)
    let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hg_maps : ∀ x ∈ P, g x ∈ T ×ˢ T := by
      rintro ⟨d, a⟩ hx
      have hdT := (Finset.mem_sigma.mp hx).1
      have haD := (Finset.mem_sigma.mp hx).2
      have hd_f := Finset.mem_filter.mp hdT
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_f.1).1
      have hdD : d ≤ D := (Finset.mem_Icc.mp hd_f.1).2
      have had : a ∣ d := Nat.dvd_of_mem_divisors haD
      have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors haD
      have hb1 : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd1 had) ha1
      exact Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.le_of_dvd hd1 had).trans hdD⟩,
          hd_f.2.squarefree_of_dvd had⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, (Nat.div_le_self d a).trans hdD⟩,
          hd_f.2.squarefree_of_dvd (Nat.div_dvd_of_dvd had)⟩⟩
    have hg_inj : Set.InjOn g (P : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨d₁, a₁⟩ hx₁ ⟨d₂, a₂⟩ hx₂ heq
      have h1 : a₁ = a₂ := congrArg Prod.fst heq
      have h2 : d₁ / a₁ = d₂ / a₂ := congrArg Prod.snd heq
      have ha1 : a₁ ∣ d₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
      have ha2 : a₂ ∣ d₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
      rw [h1] at h2
      have hd_eq : d₁ = d₂ := by
        calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' ha1).symm
          _ = a₂ * (d₁ / a₂) := by rw [h1]
          _ = a₂ * (d₂ / a₂) := by rw [h2]
          _ = d₂ := Nat.mul_div_cancel' ha2
      subst hd_eq h1
      rfl
    have hprod_sum : (∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) ≤
        (∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ))) *
          (∑ b ∈ T, ((r : ℝ) ^ b.primeFactors.card / (b : ℝ))) := by
      have himg : (∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
            ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) =
          ∑ y ∈ P.image g, ((r : ℝ) ^ y.1.primeFactors.card / (y.1 : ℝ)) *
            ((r : ℝ) ^ y.2.primeFactors.card / (y.2 : ℝ)) :=
        (Finset.sum_image (f := fun y : ℕ × ℕ => ((r : ℝ) ^ y.1.primeFactors.card / (y.1 : ℝ)) *
          ((r : ℝ) ^ y.2.primeFactors.card / (y.2 : ℝ))) hg_inj).symm
      rw [himg, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hg_maps x hx
      · intro y _ _
        exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
          (div_nonneg (by positivity) (Nat.cast_nonneg _))
    have hS_le_T : ∑ d ∈ S, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤
        ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hST
      intro _ _ _; positivity
    have hT_eq : ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) =
        ∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_congr rfl hinner]
      exact (Finset.sum_sigma (s := T) (t := fun d => d.divisors)
        (f := fun x => ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
          ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)))).symm
    have hharm_nn : 0 ≤ (harmonic D : ℝ) := harmonic_nonneg D
    calc ∑ d ∈ S, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ))
        ≤ ∑ d ∈ T, (((2 ^ (k + 1) : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := hS_le_T
      _ = ∑ x ∈ P, ((r : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) *
            ((r : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)) := hT_eq
      _ ≤ (∑ a ∈ T, ((r : ℝ) ^ a.primeFactors.card / (a : ℝ))) *
            (∑ b ∈ T, ((r : ℝ) ^ b.primeFactors.card / (b : ℝ))) := hprod_sum
      _ ≤ (harmonic D : ℝ) ^ r * (harmonic D : ℝ) ^ r :=
            mul_le_mul hih hih (Finset.sum_nonneg (fun _ _ =>
              div_nonneg (by positivity) (Nat.cast_nonneg _))) (pow_nonneg hharm_nn r)
      _ = (harmonic D : ℝ) ^ (2 ^ (k + 1)) := by
            rw [← pow_add, show r + r = 2 ^ (k + 1) by dsimp [r]; ring]

lemma sum_inv_totient_le (D : ℕ) (S : Finset ℕ) (hS : S ⊆ (Finset.Icc 1 D).filter Squarefree) :
    ∑ d ∈ S, (d.totient : ℝ)⁻¹ ≤ (harmonic D : ℝ) ^ 2 := by
  have hle : ∑ d ∈ S, (d.totient : ℝ)⁻¹ ≤
      ∑ d ∈ S, (((2 ^ 1 : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdf := Finset.mem_filter.mp (hS hd)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdf.1).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv : (d.totient : ℝ)⁻¹ =
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← totient_div_self_eq_prod d (by omega)]
      field_simp [hdR.ne', (by exact_mod_cast (Nat.totient_pos.mpr hd1).ne' : (d.totient : ℝ) ≠ 0)]
    rw [hdiv, div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _ ∈ d.primeFactors, (2 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [div_le_iff₀ h1]
            linarith
      _ = ((2 ^ 1 : ℕ) : ℝ) ^ d.primeFactors.card := by simp
  simpa using hle.trans (sum_two_pow_omega_div_le D 1 S hS)

lemma sum_nine_pow_div_totient_le {N R : ℕ} (hN : Even N) :
    ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) ≤
      (harmonic (R ^ 2) : ℝ) ^ 16 := by
  have hsub : DsetSquare N R ⊆ (Finset.Icc 1 (R ^ 2)).filter Squarefree := by
    intro d hd
    have hmem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩, hmem.2.2.1⟩
  have hle : ∑ d ∈ DsetSquare N R, (9 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) ≤
      ∑ d ∈ DsetSquare N R, (((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hmem := mem_Dset_iff.mp (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := hmem.1
    have hd_cop : Nat.Coprime d N := hmem.2.2.2
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv : (d.totient : ℝ)⁻¹ =
        (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← totient_div_self_eq_prod d (by omega)]
      field_simp [hdR.ne', (by exact_mod_cast (Nat.totient_pos.mpr hd1).ne' : (d.totient : ℝ) ≠ 0)]
    rw [div_eq_mul_inv, hdiv, ← mul_assoc, mul_comm ((9 : ℝ) ^ d.primeFactors.card) (d : ℝ)⁻¹,
        mul_assoc, div_eq_mul_inv ((((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card)) (d : ℝ),
        mul_comm _ (d : ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.prod_const (b := (9 : ℝ)), ← Finset.prod_mul_distrib]
    calc ∏ p ∈ d.primeFactors, (9 : ℝ) * ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _ ∈ d.primeFactors, (16 : ℝ) := by
          apply prod_le_prod_nonneg
          · intro p hp
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_of_coprime_even hN hd_cop hp
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · intro p hp
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_of_coprime_even hN hd_cop hp
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [mul_div_assoc', div_le_iff₀ h1]
            linarith
      _ = ((2 ^ 4 : ℕ) : ℝ) ^ d.primeFactors.card := by
          rw [Finset.prod_const]
          norm_num
  simpa using hle.trans (sum_two_pow_omega_div_le (R ^ 2) 4 (DsetSquare N R) hsub)

end
end ChenG3SwitchedUpper
-- Adapted from goldbach-proofs, ChenG3SwitchedUpper.lean, revision d70099a1f (Apache-2.0).
