import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth5
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 4. Lyapunov Recurrences `τ_n`, `τ'_n`, and Tail Bounds `C₁(ε), C₂(ε)` (BJS v6 Lemmas 11, 12, 14) -/

section LyapunovBounds

/-- Single piecewise `ξ_{s₀}` branch (multiplied by `τ_{n-1}`) in BJS v6 Lemma 11. -/
def xiTermBJS (κ γ : ℝ) (c_seq : ℕ → ℝ) (ε : ℝ) (n : ℕ) (τ_prev : ℝ) : ℝ :=
  τ_prev * (κ + (γ + κ) * ε) + 2 * γ * (c_seq (n - 1)) ^ (n - 2) + 2 * (c_seq n) ^ (n - 1)

/-- Odd `1 ≤ s ≤ 3` branch `\tilde{ξ}` (multiplied by `τ_{n-1}`) in BJS v6 Lemma 11. -/
def xiTildeTermBJS (c_seq : ℕ → ℝ) (ε : ℝ) (n : ℕ) (τ_prev : ℝ) : ℝ :=
  τ_prev * (kappaTilde + (5 + 4 * ε) * ε) +
    6 * (1 + ε) * (c_seq (n - 1)) ^ (n - 2) + 2 * (2 + ε) * (c_seq n) ^ (n - 1)

/-- BJS v6 Lemma 11 Lyapunov sequence `τ_n(ε)` (`tauBJS c_seq ε`). -/
def tauBJS (c_seq : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | n + 2 =>
    let τ_prev := tauBJS c_seq ε (n + 1)
    let m := n + 2
    if Even m then
      max (xiTermBJS kappa2 (gammaBJS 2) c_seq ε m τ_prev)
        (max (xiTermBJS kappa22 (gammaBJS (22 / 10)) c_seq ε m τ_prev)
          (max (xiTermBJS kappa24 (gammaBJS (24 / 10)) c_seq ε m τ_prev)
            (max (xiTermBJS kappa26 (gammaBJS (26 / 10)) c_seq ε m τ_prev)
              (max (xiTermBJS kappa28 (gammaBJS (28 / 10)) c_seq ε m τ_prev)
                (xiTermBJS kappa3 (gammaBJS 3) c_seq ε m τ_prev)))))
    else
      max (xiTermBJS kappa3 (gammaBJS 3) c_seq ε m τ_prev)
        (xiTildeTermBJS c_seq ε m τ_prev)

/-- BJS v6 Lemma 12 dominating linear recurrence `τ'_n(ε)` (`tauPrimeBJS c_seq ε`). -/
def tauPrimeBJS (c_seq : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | n + 2 =>
    tauPrimeBJS c_seq ε (n + 1) * (kappa2 + (gammaBJS 2 + kappa2) * ε) +
      (8 * Real.exp 1 / 3) * (c_seq (n + 1)) ^ n +
      2 * (2 + ε) * (c_seq (n + 2)) ^ (n + 1)

theorem tauBJS_zero (c_seq : ℕ → ℝ) (ε : ℝ) : tauBJS c_seq ε 0 = 0 := rfl
theorem tauBJS_one (c_seq : ℕ → ℝ) (ε : ℝ) : tauBJS c_seq ε 1 = 3 := rfl
theorem tauPrimeBJS_zero (c_seq : ℕ → ℝ) (ε : ℝ) : tauPrimeBJS c_seq ε 0 = 0 := rfl
theorem tauPrimeBJS_one (c_seq : ℕ → ℝ) (ε : ℝ) : tauPrimeBJS c_seq ε 1 = 3 := rfl

theorem tauBJS_nonneg {c_seq : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ n, 1 ≤ n → 0 ≤ c_seq n) : ∀ n, 0 ≤ tauBJS c_seq ε n
  | 0 => le_rfl
  | 1 => by norm_num [tauBJS]
  | n + 2 => by
    have hprev := tauBJS_nonneg hε hc (n + 1)
    have hc1 : 0 ≤ c_seq (n + 1) := hc (n + 1) (by omega)
    have hc2 : 0 ≤ c_seq (n + 2) := hc (n + 2) (by omega)
    have hk3 : 0 ≤ kappa3 := by unfold kappa3; norm_num
    have hg3 : 0 ≤ gammaBJS 3 := by rw [gammaBJS_three]; positivity
    have hxi3 : 0 ≤ xiTermBJS kappa3 (gammaBJS 3) c_seq ε (n + 2) (tauBJS c_seq ε (n + 1)) := by
      unfold xiTermBJS
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
      positivity
    rw [tauBJS]
    split_ifs
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right hxi3))))
    · exact le_max_of_le_left hxi3

private lemma E_bjs_step_from_contraction {c_seq : ℕ → ℝ} {ε κ γ : ℝ}
    (hε0 : 0 < ε) (hc : ValidDecaySeq c_seq)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hIH : ∀ t, 1 ≤ t → E_bjs (1 + ε) m t ≤ ε * tauBJS c_seq ε m * Real.exp 2 * h_bjs t)
    {s : ℝ} (hs2 : 2 ≤ s) (hs_lt : s < (m : ℝ) + 3)
    (hE_eq : E_bjs (1 + ε) (m + 1) s =
      ε * (fHat m (s - 1) + E_bjs (1 + ε) m (s - 1)) +
        ((1 + ε) / s) * (∫ t in s..((m : ℝ) + 4), E_bjs (1 + ε) m (t - 1)) +
        (ε / s) * ∫ t in s..((m : ℝ) + 4), fHat m (t - 1))
    (hf_tail : fHat (m + 1) s = (1 / s) * ∫ t in s..((m : ℝ) + 4), fHat m (t - 1))
    (hh_shift : h_bjs (s - 1) ≤ γ * h_bjs s)
    (hH_bound : ∫ t in s..((m : ℝ) + 4), h_bjs (t - 1) ≤ κ * s * h_bjs s) :
    E_bjs (1 + ε) (m + 1) s ≤
      ε * xiTermBJS κ γ c_seq ε (m + 1) (tauBJS c_seq ε m) * Real.exp 2 * h_bjs s := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs_sub1 : 1 ≤ s - 1 := by linarith
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hτ_nn : 0 ≤ tauBJS c_seq ε m := tauBJS_nonneg hε0.le (fun k hk => (hc.1 k hk).1.le) m
  have hf_pt : fHat m (s - 1) ≤ 2 * Real.exp 2 * (c_seq m) ^ (m - 1) * h_bjs (s - 1) :=
    hc.2 m (s - 1) hm1 hs_sub1
  have hE_pt : E_bjs (1 + ε) m (s - 1) ≤ ε * tauBJS c_seq ε m * Real.exp 2 * h_bjs (s - 1) :=
    hIH (s - 1) hs_sub1
  have hE_int : ∫ t in s..((m : ℝ) + 4), E_bjs (1 + ε) m (t - 1) ≤
      ε * tauBJS c_seq ε m * Real.exp 2 * ∫ t in s..((m : ℝ) + 4), h_bjs (t - 1) := by
    have hE_anti := E_bjs_antitone hK1 hm1
    have hi1 : IntervalIntegrable (fun t => E_bjs (1 + ε) m (t - 1)) volume s ((m : ℝ) + 4) := by
      refine AntitoneOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      intro x hx y hy hxy
      exact hE_anti (by simp only [Set.mem_Ici]; linarith [hx.1])
        (by simp only [Set.mem_Ici]; linarith [hy.1]) (by linarith)
    have hi2 : IntervalIntegrable (fun t => ε * tauBJS c_seq ε m * Real.exp 2 * h_bjs (t - 1))
        volume s ((m : ℝ) + 4) :=
      (continuous_const.mul (h_bjs_continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hi1 hi2 fun t ht =>
      hIH (t - 1) (by linarith [ht.1])
  have hf_int_eq : (ε / s) * ∫ t in s..((m : ℝ) + 4), fHat m (t - 1) = ε * fHat (m + 1) s := by
    rw [hf_tail]; field_simp [hs0.ne']
  have hf_succ : fHat (m + 1) s ≤ 2 * Real.exp 2 * (c_seq (m + 1)) ^ m * h_bjs s := by
    simpa using hc.2 (m + 1) s (by omega) hs1
  have h1 : ε * (fHat m (s - 1) + E_bjs (1 + ε) m (s - 1)) ≤
      ε * Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) * (γ * h_bjs s) := by
    have hsum : fHat m (s - 1) + E_bjs (1 + ε) m (s - 1) ≤
        Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) * h_bjs (s - 1) := by
      linarith
    have hcoeff_nn : 0 ≤ Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) := by
      have hc_nn : 0 ≤ c_seq m := (hc.1 m hm1).1.le
      positivity
    have hprod : Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) * h_bjs (s - 1) ≤
        Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) * (γ * h_bjs s) :=
      mul_le_mul_of_nonneg_left hh_shift hcoeff_nn
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans hprod) hε0.le
    linarith
  have h2 : ((1 + ε) / s) * ∫ t in s..((m : ℝ) + 4), E_bjs (1 + ε) m (t - 1) ≤
      ε * Real.exp 2 * ((1 + ε) * tauBJS c_seq ε m * κ) * h_bjs s := by
    have hcoeff_nn : 0 ≤ ε * tauBJS c_seq ε m * Real.exp 2 := by positivity
    have hI' : ∫ t in s..((m : ℝ) + 4), E_bjs (1 + ε) m (t - 1) ≤
        ε * tauBJS c_seq ε m * Real.exp 2 * (κ * s * h_bjs s) :=
      hE_int.trans (mul_le_mul_of_nonneg_left hH_bound hcoeff_nn)
    have hmul := mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ (1 + ε) / s)
    have hid : ((1 + ε) / s) * (ε * tauBJS c_seq ε m * Real.exp 2 * (κ * s * h_bjs s)) =
        ε * Real.exp 2 * ((1 + ε) * tauBJS c_seq ε m * κ) * h_bjs s := by
      field_simp [hs0.ne']
    linarith
  have h3 : (ε / s) * ∫ t in s..((m : ℝ) + 4), fHat m (t - 1) ≤
      ε * Real.exp 2 * (2 * (c_seq (m + 1)) ^ m) * h_bjs s := by
    rw [hf_int_eq]
    have hmul := mul_le_mul_of_nonneg_left hf_succ hε0.le
    exact hmul.trans_eq (by ring)
  rw [hE_eq]
  have hxi : xiTermBJS κ γ c_seq ε (m + 1) (tauBJS c_seq ε m) =
      tauBJS c_seq ε m * (κ + (γ + κ) * ε) + 2 * γ * (c_seq m) ^ (m - 1) + 2 * (c_seq (m + 1)) ^ m := by
    unfold xiTermBJS
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
  have hsum_all :
      ε * (fHat m (s - 1) + E_bjs (1 + ε) m (s - 1)) +
        ((1 + ε) / s) * (∫ t in s..((m : ℝ) + 4), E_bjs (1 + ε) m (t - 1)) +
        (ε / s) * ∫ t in s..((m : ℝ) + 4), fHat m (t - 1) ≤
      ε * Real.exp 2 * (2 * (c_seq m) ^ (m - 1) + ε * tauBJS c_seq ε m) * (γ * h_bjs s) +
        ε * Real.exp 2 * ((1 + ε) * tauBJS c_seq ε m * κ) * h_bjs s +
        ε * Real.exp 2 * (2 * (c_seq (m + 1)) ^ m) * h_bjs s :=
    (add_le_add (add_le_add h1 h2) h3)
  exact hsum_all.trans_eq (by rw [hxi]; ring)

private lemma E_bjs_step_tilde {c_seq : ℕ → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hc : ValidDecaySeq c_seq)
    {m' : ℕ} (hm1 : 1 ≤ m' + 1) (hev : ¬Even (m' + 2)) (hodd : Odd (m' + 2)) (hm3 : 3 ≤ m' + 2)
    (hIH : ∀ t, 1 ≤ t → E_bjs (1 + ε) (m' + 1) t ≤ ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 * h_bjs t)
    {s : ℝ} (hs1 : 1 ≤ s) (hs3_lt : s < 3) :
    E_bjs (1 + ε) (m' + 2) s ≤
      ε * xiTildeTermBJS c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) * Real.exp 2 * h_bjs s := by
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hcast_M : ((m' + 2 : ℕ) : ℝ) + 3 = ((m' + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
  have hsub1 : m' + 2 - 1 = m' + 1 := by omega
  have hE_eq : E_bjs (1 + ε) (m' + 2) s =
      (3 * (1 + ε) * (1 + ε - 1) / s) * (fHat (m' + 1) 2 + E_bjs (1 + ε) (m' + 1) 2) +
        ((1 + ε) ^ 2 / s) * (∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4,
          E_bjs (1 + ε) (m' + 1) (t - 1)) +
        (((1 + ε) ^ 2 - 1) / s) * ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4,
          fHat (m' + 1) (t - 1) := by
    have h0 := E_bjs_seq_odd_of_Ico (fun _ => 1 + ε) hm3 hodd hs1 hs3_lt
    rw [hcast_M, hsub1] at h0
    simpa only [E_bjs] using h0
  have hs0 : 0 < s := by linarith
  have hf_pt : fHat (m' + 1) 2 ≤ 2 * Real.exp 2 * (c_seq (m' + 1)) ^ m' * h_bjs 2 := by
    simpa using hc.2 (m' + 1) 2 hm1 (by norm_num)
  have hE_pt : E_bjs (1 + ε) (m' + 1) 2 ≤
      ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 * h_bjs 2 := hIH 2 (by norm_num)
  have hE_int : ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, E_bjs (1 + ε) (m' + 1) (t - 1) ≤
      ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 *
        ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, h_bjs (t - 1) := by
    have hE_anti := E_bjs_antitone hK1 hm1
    have hi1 : IntervalIntegrable (fun t => E_bjs (1 + ε) (m' + 1) (t - 1)) volume 3
        (((m' + 1 : ℕ) : ℝ) + 4) := by
      refine AntitoneOn.intervalIntegrable ?_
      rw [uIcc_of_le (by push_cast; linarith)]
      intro x hx y hy hxy
      exact hE_anti (by simp only [Set.mem_Ici]; linarith [hx.1])
        (by simp only [Set.mem_Ici]; linarith [hy.1]) (by linarith)
    have hi2 : IntervalIntegrable
        (fun t => ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 * h_bjs (t - 1)) volume 3
        (((m' + 1 : ℕ) : ℝ) + 4) :=
      (continuous_const.mul (h_bjs_continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by push_cast; linarith) hi1 hi2 fun t ht =>
      hIH (t - 1) (by linarith [ht.1])
  have h9 := three_div_mul_h_bjs_two_le hs1 hs3_lt.le
  have hH := H_bjs_three_le_tilde hs1 hs3_lt.le (M := ((m' + 1 : ℕ) : ℝ) + 4)
    (by push_cast; linarith)
  have hf_tail_s : (1 / s) * ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1) =
      fHat (m' + 2) s := by
    have hnot1 : ¬ s < 1 := not_lt.mpr hs1
    have hmod : (m' + 2) % 2 ≠ 0 := fun h0 => hev (Nat.even_iff.mpr h0)
    have hmax3 : max 3 s = 3 := max_eq_left hs3_lt.le
    have hs_def : fHat (m' + 2) s =
        (1 / s) * ∫ t in (3 : ℝ)..((m' : ℝ) + 4), fHat (m' + 1) (t - 1) := by
      rw [fHat]; simp only [hnot1, ↓reduceIte, hmod, hmax3]
    have hcont_f : ContinuousOn (fun t => fHat (m' + 1) (t - 1)) (Set.Ici 2) :=
      (fHat_continuousOn (m' + 1) hm1).comp (continuousOn_id.sub continuousOn_const)
        fun t ht => by simp only [Set.mem_Ici] at ht ⊢; linarith
    have hi1 : IntervalIntegrable (fun t => fHat (m' + 1) (t - 1)) volume 3 ((m' : ℝ) + 4) :=
      (hcont_f.mono fun t ht => by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => fHat (m' + 1) (t - 1)) volume
        ((m' : ℝ) + 4) (((m' + 1 : ℕ) : ℝ) + 4) :=
      (hcont_f.mono fun t ht => by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
    have hzero : ∫ t in ((m' : ℝ) + 4)..(((m' + 1 : ℕ) : ℝ) + 4), fHat (m' + 1) (t - 1) = 0 := by
      have hEq : EqOn (fun t => fHat (m' + 1) (t - 1)) (fun _ => 0)
          (uIcc ((m' : ℝ) + 4) (((m' + 1 : ℕ) : ℝ) + 4)) := by
        intro t ht
        rw [uIcc_of_le (by push_cast; linarith)] at ht
        exact fHat_support (m' + 1) hm1 (by push_cast; linarith [ht.1])
      rw [integral_congr hEq, intervalIntegral.integral_zero]
    have hadd := integral_add_adjacent_intervals hi1 hi2
    rw [hs_def]
    congr 1
    linarith
  have hf_succ : fHat (m' + 2) s ≤ 2 * Real.exp 2 * (c_seq (m' + 2)) ^ (m' + 1) * h_bjs s := by
    simpa using hc.2 (m' + 2) s (by omega) hs1
  have hτ1_nn : 0 ≤ tauBJS c_seq ε (m' + 1) :=
    tauBJS_nonneg hε0.le (fun k hk => (hc.1 k hk).1.le) (m' + 1)
  have hc1_nn : 0 ≤ (c_seq (m' + 1)) ^ m' := pow_nonneg (hc.1 (m' + 1) hm1).1.le m'
  have hterm1 : (3 * (1 + ε) * (1 + ε - 1) / s) * (fHat (m' + 1) 2 + E_bjs (1 + ε) (m' + 1) 2) ≤
      ε * Real.exp 2 * (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
        6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s := by
    have hsum : fHat (m' + 1) 2 + E_bjs (1 + ε) (m' + 1) 2 ≤
        Real.exp 2 * (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1)) * h_bjs 2 := by
      linarith
    have hcoeff : 0 ≤ (1 + ε) * ε * Real.exp 2 *
        (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1)) := by positivity
    have h1 : (3 * (1 + ε) * (1 + ε - 1) / s) * (fHat (m' + 1) 2 + E_bjs (1 + ε) (m' + 1) 2) ≤
        ((1 + ε) * ε * Real.exp 2 *
          (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1))) * ((3 / s) * h_bjs 2) := by
      have hid1 : 3 * (1 + ε) * (1 + ε - 1) / s = 3 * (1 + ε) * ε / s := by ring
      have hid2 : (3 * (1 + ε) * ε / s) *
            (Real.exp 2 * (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1)) * h_bjs 2) =
          ((1 + ε) * ε * Real.exp 2 *
            (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1))) * ((3 / s) * h_bjs 2) := by
        ring
      rw [hid1]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3 * (1 + ε) * ε / s)).trans_eq hid2
    have h2 : ((1 + ε) * ε * Real.exp 2 *
          (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1))) * ((3 / s) * h_bjs 2) ≤
        ((1 + ε) * ε * Real.exp 2 *
          (2 * (c_seq (m' + 1)) ^ m' + ε * tauBJS c_seq ε (m' + 1))) * (3 * h_bjs s) :=
      mul_le_mul_of_nonneg_left h9 hcoeff
    exact (h1.trans h2).trans_eq (by ring)
  have hterm2 : ((1 + ε) ^ 2 / s) * ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4,
        E_bjs (1 + ε) (m' + 1) (t - 1) ≤
      ε * Real.exp 2 * ((1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s := by
    have hcoeff_nn : 0 ≤ ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 := by positivity
    have h1 := hE_int.trans (mul_le_mul_of_nonneg_left hH hcoeff_nn)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + ε) ^ 2 / s)
    have hid : (1 + ε) ^ 2 / s * (ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 * (kappaTilde * s * h_bjs s)) =
        ε * Real.exp 2 * ((1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s := by
      field_simp [hs0.ne']
    exact hmul.trans_eq hid
  have hterm3 : (((1 + ε) ^ 2 - 1) / s) *
        ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1) ≤
      ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s := by
    have hid : (((1 + ε) ^ 2 - 1) / s) *
          ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1) =
        ε * (2 + ε) * ((1 / s) * ∫ t in (3 : ℝ)..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1)) := by
      field_simp [hs0.ne']; ring
    rw [hid, hf_tail_s]
    have hmul := mul_le_mul_of_nonneg_left hf_succ (by positivity : 0 ≤ ε * (2 + ε))
    exact hmul.trans_eq (by ring)
  have hkt_le1 : kappaTilde ≤ 1 := by unfold kappaTilde; norm_num
  have hτ_coeff : 3 * (1 + ε) * ε + (1 + ε) ^ 2 * kappaTilde ≤ kappaTilde + (5 + 4 * ε) * ε := by
    have h1 : (1 + ε) ^ 2 * kappaTilde = kappaTilde + (2 * ε + ε ^ 2) * kappaTilde := by ring
    have h2 : (2 * ε + ε ^ 2) * kappaTilde ≤ (2 * ε + ε ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hkt_le1 (by positivity)
    linarith
  have hτ_prod : (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
        (1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) ≤
      tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε) := by
    calc (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
          (1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1))
        = (3 * (1 + ε) * ε + (1 + ε) ^ 2 * kappaTilde) * tauBJS c_seq ε (m' + 1) := by ring
      _ ≤ (kappaTilde + (5 + 4 * ε) * ε) * tauBJS c_seq ε (m' + 1) :=
          mul_le_mul_of_nonneg_right hτ_coeff hτ1_nn
      _ = tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε) := by ring
  have hxi_tilde : xiTildeTermBJS c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) =
      tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε) +
        6 * (1 + ε) * (c_seq (m' + 1)) ^ m' + 2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1) := by
    unfold xiTildeTermBJS
    rw [show m' + 2 - 1 = m' + 1 by omega, show m' + 2 - 2 = m' by omega]
  have h0 : ε * Real.exp 2 * (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
        (1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s ≤
      ε * Real.exp 2 * (tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε)) * h_bjs s := by
    have h1 := mul_le_mul_of_nonneg_left hτ_prod (by positivity : 0 ≤ ε * Real.exp 2)
    exact mul_le_mul_of_nonneg_right h1 (h_bjs_nonneg s)
  rw [hE_eq]
  have hsum_all := add_le_add (add_le_add hterm1 hterm2) hterm3
  have hstep2 :
      ε * Real.exp 2 * (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
            6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s +
          ε * Real.exp 2 * ((1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s +
          ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s ≤
      ε * Real.exp 2 * (tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε)) * h_bjs s +
          ε * Real.exp 2 * (6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s +
          ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s := by
    have h_eq1 :
        ε * Real.exp 2 * (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
              6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s +
            ε * Real.exp 2 * ((1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s +
            ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s =
        ε * Real.exp 2 * (3 * (1 + ε) * ε * tauBJS c_seq ε (m' + 1) +
              (1 + ε) ^ 2 * kappaTilde * tauBJS c_seq ε (m' + 1)) * h_bjs s +
            ε * Real.exp 2 * (6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s +
            ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s := by ring
    rw [h_eq1]
    exact add_le_add (add_le_add h0 le_rfl) le_rfl
  have h_eq2 :
      ε * Real.exp 2 * (tauBJS c_seq ε (m' + 1) * (kappaTilde + (5 + 4 * ε) * ε)) * h_bjs s +
          ε * Real.exp 2 * (6 * (1 + ε) * (c_seq (m' + 1)) ^ m') * h_bjs s +
          ε * Real.exp 2 * (2 * (2 + ε) * (c_seq (m' + 2)) ^ (m' + 1)) * h_bjs s =
      ε * xiTildeTermBJS c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) * Real.exp 2 * h_bjs s := by
    rw [hxi_tilde]; ring
  exact (hsum_all.trans hstep2).trans_eq h_eq2

/-- **BJS v6 Lemma 11**: `E_bjs (1 + ε) n s ≤ ε * tauBJS c_seq ε n * exp 2 * h_bjs s`
for all `n ≥ 1`, `s ≥ 1`, `0 < ε ≤ 1 / 74`, and `ValidDecaySeq c_seq`. -/
theorem E_bjs_le_tauBJS {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (_hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) :
    ∀ (n : ℕ) (s : ℝ), 1 ≤ n → 1 ≤ s →
      E_bjs (1 + ε) n s ≤ ε * tauBJS c_seq ε n * Real.exp 2 * h_bjs s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · omega
    rcases m with _ | m'
    · -- `n = 1`
      intro s _ hs1
      rw [tauBJS_one]
      by_cases hs3 : s < 3
      · rw [E_bjs, E_bjs_seq_one_of_Ico _ hs1 hs3]
        have h9 := three_div_mul_h_bjs_two_le hs1 hs3.le
        rw [h_bjs_of_le_two (le_refl 2)] at h9
        have h1 : (3 / s) ≤ 3 * Real.exp 2 * h_bjs s := by
          have hmul := mul_le_mul_of_nonneg_left h9 (Real.exp_pos 2).le
          have h22 : Real.exp 2 * ((3 / s) * Real.exp (-2)) = 3 / s := by
            rw [mul_left_comm, ← Real.exp_add]; norm_num
          rw [h22] at hmul
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hε0.le
        have hid : ε * (3 / s) = (3 / s) * (1 + ε - 1) := by ring
        linarith
      · rw [E_bjs, E_bjs_seq_one_of_ge_three _ (le_of_not_gt hs3)]
        have := h_bjs_nonneg s
        positivity
    · -- `n = m' + 2`
      intro s _ hs1
      have hm1 : 1 ≤ m' + 1 := by omega
      have hIH : ∀ t, 1 ≤ t →
          E_bjs (1 + ε) (m' + 1) t ≤ ε * tauBJS c_seq ε (m' + 1) * Real.exp 2 * h_bjs t :=
        fun t ht => ih (m' + 1) (by omega) t hm1 ht
      have hK1 : 1 ≤ 1 + ε := by linarith
      have hτ_nn : 0 ≤ tauBJS c_seq ε (m' + 2) :=
        tauBJS_nonneg hε0.le (fun k hk => (hc.1 k hk).1.le) (m' + 2)
      by_cases hs_supp : (m' : ℝ) + 4 ≤ s
      · rw [E_bjs, E_bjs_seq_support _ (m' + 2) (by omega) (by push_cast; linarith)]
        have := h_bjs_nonneg s
        positivity
      · have hs_lt : s < (m' : ℝ) + 4 := lt_of_not_ge hs_supp
        have hcast_M : ((m' + 2 : ℕ) : ℝ) + 3 = ((m' + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
        have hcast_m1 : ((m' + 1 : ℕ) : ℝ) + 3 = (m' : ℝ) + 4 := by push_cast; ring
        have hsub1 : m' + 2 - 1 = m' + 1 := by omega
        by_cases hev : Even (m' + 2)
        · have hge2 : ∀ u : ℝ, 2 ≤ u → u < (m' : ℝ) + 4 →
              E_bjs (1 + ε) (m' + 2) u ≤ ε * tauBJS c_seq ε (m' + 2) * Real.exp 2 * h_bjs u := by
            intro u hu2 hu_lt
            have hE_eq : E_bjs (1 + ε) (m' + 1 + 1) u =
                ε * (fHat (m' + 1) (u - 1) + E_bjs (1 + ε) (m' + 1) (u - 1)) +
                  ((1 + ε) / u) * (∫ t in u..((m' + 1 : ℕ) : ℝ) + 4, E_bjs (1 + ε) (m' + 1) (t - 1)) +
                  (ε / u) * ∫ t in u..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1) := by
              have h0 := E_bjs_seq_even_of_ge_two (fun _ => 1 + ε) (n := m' + 2) (by omega) hev hu2
              rw [hcast_M, hsub1] at h0
              simpa only [E_bjs, add_sub_cancel_left] using h0
            have hf_tail := (fHat_tail_integral (m' + 1) hm1 (s := u) (M := ((m' + 1 : ℕ) : ℝ) + 4)
              (by push_cast; linarith)).1 hev hu2
            have hstep : ∀ {κ γ : ℝ},
                h_bjs (u - 1) ≤ γ * h_bjs u →
                ∫ t in u..((m' + 1 : ℕ) : ℝ) + 4, h_bjs (t - 1) ≤ κ * u * h_bjs u →
                E_bjs (1 + ε) (m' + 2) u ≤
                  ε * xiTermBJS κ γ c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) * Real.exp 2 * h_bjs u :=
              fun hh hH => E_bjs_step_from_contraction hε0 hc hm1 hIH hu2
                (by rw [hcast_m1]; exact hu_lt) hE_eq hf_tail hh hH
            have hτ_def : tauBJS c_seq ε (m' + 2) =
                max (xiTermBJS kappa2 (gammaBJS 2) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                  (max (xiTermBJS kappa22 (gammaBJS (22 / 10)) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                    (max (xiTermBJS kappa24 (gammaBJS (24 / 10)) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                      (max (xiTermBJS kappa26 (gammaBJS (26 / 10)) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                        (max (xiTermBJS kappa28 (gammaBJS (28 / 10)) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                          (xiTermBJS kappa3 (gammaBJS 3) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1))))))) := by
              conv_lhs => rw [tauBJS]
              simp only [hev, ↓reduceIte]
            have finish : ∀ {ξ : ℝ},
                E_bjs (1 + ε) (m' + 2) u ≤ ε * ξ * Real.exp 2 * h_bjs u →
                ξ ≤ tauBJS c_seq ε (m' + 2) →
                E_bjs (1 + ε) (m' + 2) u ≤ ε * tauBJS c_seq ε (m' + 2) * Real.exp 2 * h_bjs u := by
              intro ξ hE hle
              have h1 : ε * ξ * Real.exp 2 * h_bjs u ≤ ε * tauBJS c_seq ε (m' + 2) * Real.exp 2 * h_bjs u := by
                have hexp : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
                have hh : 0 ≤ h_bjs u := h_bjs_nonneg u
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hε0.le) hexp) hh
              exact hE.trans h1
            have huM : u ≤ ((m' + 1 : ℕ) : ℝ) + 4 := by push_cast; linarith
            by_cases hu22 : u ≤ 22 / 10
            · refine finish (hstep (h_bjs_sub_one_le.1 (s₀ := 2) (by norm_num) hu2 (by linarith))
                (H_bjs_le_two hu2 huM)) ?_
              rw [hτ_def]; exact le_max_left _ _
            · by_cases hu24 : u ≤ 24 / 10
              · refine finish (hstep (h_bjs_sub_one_le.1 (s₀ := 22 / 10) (by norm_num) hu2 (by linarith))
                  (H_bjs_le_two_two (le_of_not_ge hu22) huM)) ?_
                rw [hτ_def]; exact le_max_of_le_right (le_max_left _ _)
              · by_cases hu26 : u ≤ 26 / 10
                · refine finish (hstep (h_bjs_sub_one_le.1 (s₀ := 24 / 10) (by norm_num) hu2 (by linarith))
                    (H_bjs_le_two_four (le_of_not_ge hu24) huM)) ?_
                  rw [hτ_def]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
                · by_cases hu28 : u ≤ 28 / 10
                  · refine finish (hstep (h_bjs_sub_one_le.1 (s₀ := 26 / 10) (by norm_num) hu2 (by linarith))
                      (H_bjs_le_two_six (le_of_not_ge hu26) huM)) ?_
                    rw [hτ_def]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
                  · by_cases hu3 : u ≤ 3
                    · refine finish (hstep (h_bjs_sub_one_le.1 (s₀ := 28 / 10) (by norm_num) hu2 (by linarith))
                        (H_bjs_le_two_eight (le_of_not_ge hu28) huM)) ?_
                      rw [hτ_def]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
                        (le_max_of_le_right (le_max_left _ _))))
                    · refine finish (hstep (h_bjs_sub_one_le.2.1 (le_of_not_ge hu3))
                        (H_bjs_le_three (le_of_not_ge hu3) huM)) ?_
                      rw [hτ_def]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
                        (le_max_of_le_right (le_max_of_le_right le_rfl))))
          by_cases hs2 : 2 ≤ s
          · exact hge2 s hs2 hs_lt
          · have hs2' : s ≤ 2 := le_of_not_ge hs2
            have hE_eq2 : E_bjs (1 + ε) (m' + 2) s = E_bjs (1 + ε) (m' + 2) 2 := by
              have hnot1 : ¬ s < 1 := not_lt.mpr hs1
              have hnot2 : ¬ (2 : ℝ) < 1 := by norm_num
              have hmod : (m' + 2) % 2 = 0 := Nat.even_iff.mp hev
              have hmax : max 2 s = 2 := max_eq_left hs2'
              simp only [E_bjs, E_bjs_seq, hnot1, hnot2, ↓reduceIte, hmod, hmax, max_self]
            have hh_eq : h_bjs 2 = h_bjs s := by rw [h_bjs_of_le_two (le_refl 2), h_bjs_of_le_two hs2']
            rw [hE_eq2, ← hh_eq]
            exact hge2 2 (le_refl 2) (by linarith : (2 : ℝ) < (m' : ℝ) + 4)
        · have hodd : Odd (m' + 2) := Nat.not_even_iff_odd.mp hev
          have hm3 : 3 ≤ m' + 2 := by obtain ⟨k, hk⟩ := hodd; omega
          have hτ_def : tauBJS c_seq ε (m' + 2) =
              max (xiTermBJS kappa3 (gammaBJS 3) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)))
                (xiTildeTermBJS c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1))) := by
            conv_lhs => rw [tauBJS]
            simp only [hev, ↓reduceIte]
          by_cases hs3 : 3 ≤ s
          · have hE_eq : E_bjs (1 + ε) (m' + 1 + 1) s =
                ε * (fHat (m' + 1) (s - 1) + E_bjs (1 + ε) (m' + 1) (s - 1)) +
                  ((1 + ε) / s) * (∫ t in s..((m' + 1 : ℕ) : ℝ) + 4, E_bjs (1 + ε) (m' + 1) (t - 1)) +
                  (ε / s) * ∫ t in s..((m' + 1 : ℕ) : ℝ) + 4, fHat (m' + 1) (t - 1) := by
              have h0 := E_bjs_seq_odd_of_ge_three (fun _ => 1 + ε) hm3 hodd hs3
              rw [hcast_M, hsub1] at h0
              simpa only [E_bjs, add_sub_cancel_left] using h0
            have hf_tail := (fHat_tail_integral (m' + 1) hm1 (s := s) (M := ((m' + 1 : ℕ) : ℝ) + 4)
              (by push_cast; linarith)).2 hodd hs3
            have hE_xi := E_bjs_step_from_contraction hε0 hc hm1 hIH (by linarith)
              (by rw [hcast_m1]; exact hs_lt) hE_eq hf_tail (h_bjs_sub_one_le.2.1 hs3)
              (H_bjs_le_three hs3 (by push_cast; linarith))
            have hle : xiTermBJS kappa3 (gammaBJS 3) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) ≤
                tauBJS c_seq ε (m' + 2) := by rw [hτ_def]; exact le_max_left _ _
            have h1 : ε * xiTermBJS kappa3 (gammaBJS 3) c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) *
                  Real.exp 2 * h_bjs s ≤
                ε * tauBJS c_seq ε (m' + 2) * Real.exp 2 * h_bjs s := by
              have hexp : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
              have hh : 0 ≤ h_bjs s := h_bjs_nonneg s
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hε0.le) hexp) hh
            exact hE_xi.trans h1
          · have hs3_lt : s < 3 := lt_of_not_ge hs3
            have hE_xi := E_bjs_step_tilde hε0 hc hm1 hev hodd hm3 hIH hs1 hs3_lt
            have hle_tau : xiTildeTermBJS c_seq ε (m' + 2) (tauBJS c_seq ε (m' + 1)) ≤
                tauBJS c_seq ε (m' + 2) := by
              rw [hτ_def]; exact le_max_right _ _
            have hexp : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
            have hh : 0 ≤ h_bjs s := h_bjs_nonneg s
            exact hE_xi.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_tau hε0.le) hexp) hh)

/-- **BJS v6 Lemma 12**: `tauBJS c_seq ε n ≤ tauPrimeBJS c_seq ε n` for `0 < ε ≤ 1 / 74`. -/
theorem tauBJS_le_tauPrimeBJS {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ∀ n, 1 ≤ n → 0 ≤ c_seq n) :
    ∀ n : ℕ, tauBJS c_seq ε n ≤ tauPrimeBJS c_seq ε n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have ih := tauBJS_le_tauPrimeBJS hε0 hε hc (n + 1)
    have hprev_nn : 0 ≤ tauBJS c_seq ε (n + 1) := tauBJS_nonneg hε0.le hc (n + 1)
    have hc1_nn : 0 ≤ (c_seq (n + 1)) ^ n := pow_nonneg (hc (n + 1) (by omega)) n
    have hc2_nn : 0 ≤ (c_seq (n + 2)) ^ (n + 1) := pow_nonneg (hc (n + 2) (by omega)) (n + 1)
    have hg2_gt : (12214027 / 10000000 : ℝ) < gammaBJS 2 := by
      rw [gammaBJS_two]; exact exp_one_fifth_gt
    have hg2_lt : gammaBJS 2 < (12214028 / 10000000 : ℝ) := by
      rw [gammaBJS_two]; exact exp_one_fifth_lt
    have hg22_lt : gammaBJS (22 / 10) < (12214028 / 10000000 : ℝ) ^ 2 := by
      have hle : (22 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      rw [show (22 / 10 : ℝ) + 1 / 5 - 2 = 2 / 5 by norm_num]
      exact exp_two_fifths_lt
    have hg24_lt : gammaBJS (24 / 10) < (12214028 / 10000000 : ℝ) ^ 3 := by
      have hle : (24 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      rw [show (24 / 10 : ℝ) + 1 / 5 - 2 = 3 / 5 by norm_num]
      exact exp_three_fifths_lt
    have hg26_lt : gammaBJS (26 / 10) < (12214028 / 10000000 : ℝ) ^ 4 := by
      have hle : (26 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      rw [show (26 / 10 : ℝ) + 1 / 5 - 2 = 4 / 5 by norm_num]
      exact exp_four_fifths_lt
    have hg28_lt : gammaBJS (28 / 10) < (27182818286 / 10000000000 : ℝ) := by
      have hle : (28 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      rw [show (28 / 10 : ℝ) + 1 / 5 - 2 = 1 by norm_num]
      exact exp_one_lt_d9'
    have hg3_lt : gammaBJS 3 < 4 * (27182818286 / 10000000000 : ℝ) / 3 := by
      rw [gammaBJS_three]
      linarith [exp_one_lt_d9']
    have hcoeff_nn : 0 ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa2; positivity
    have h2_le_8e3 : ∀ γ : ℝ, γ ≤ 4 * Real.exp 1 / 3 → 2 * γ ≤ 8 * Real.exp 1 / 3 := fun γ hγ => by
      linarith
    have hg2_le : gammaBJS 2 ≤ 4 * Real.exp 1 / 3 := by
      rw [gammaBJS_two]
      have h1 : Real.exp (1 / 5 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 1]
    have hg22_le : gammaBJS (22 / 10) ≤ 4 * Real.exp 1 / 3 := by
      have hle : (22 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      have h1 : Real.exp (22 / 10 + 1 / 5 - 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 1]
    have hg24_le : gammaBJS (24 / 10) ≤ 4 * Real.exp 1 / 3 := by
      have hle : (24 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      have h1 : Real.exp (24 / 10 + 1 / 5 - 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 1]
    have hg26_le : gammaBJS (26 / 10) ≤ 4 * Real.exp 1 / 3 := by
      have hle : (26 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      have h1 : Real.exp (26 / 10 + 1 / 5 - 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 1]
    have hg28_le : gammaBJS (28 / 10) ≤ 4 * Real.exp 1 / 3 := by
      have hle : (28 / 10 : ℝ) ≤ 14 / 5 := by norm_num
      simp only [gammaBJS, hle, ↓reduceIte]
      have h1 : Real.exp (28 / 10 + 1 / 5 - 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 1]
    have hxi_le : ∀ {κ γ : ℝ},
        0 ≤ κ → 0 ≤ γ →
        κ + (γ + κ) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε →
        γ ≤ 4 * Real.exp 1 / 3 →
        xiTermBJS κ γ c_seq ε (n + 2) (tauBJS c_seq ε (n + 1)) ≤ tauPrimeBJS c_seq ε (n + 2) := by
      intro κ γ hκ0 hγ0 hκγ hγ
      unfold xiTermBJS tauPrimeBJS
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
      have h1 : tauBJS c_seq ε (n + 1) * (κ + (γ + κ) * ε) ≤
          tauPrimeBJS c_seq ε (n + 1) * (kappa2 + (gammaBJS 2 + kappa2) * ε) :=
        mul_le_mul ih hκγ (by positivity) (hprev_nn.trans ih)
      have h2 : 2 * γ * (c_seq (n + 1)) ^ n ≤ (8 * Real.exp 1 / 3) * (c_seq (n + 1)) ^ n :=
        mul_le_mul_of_nonneg_right (h2_le_8e3 γ hγ) hc1_nn
      have h3 : 2 * (c_seq (n + 2)) ^ (n + 1) ≤ 2 * (2 + ε) * (c_seq (n + 2)) ^ (n + 1) := by
        nlinarith
      linarith
    have hk22 : kappa22 + (gammaBJS (22 / 10) + kappa22) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa22 kappa2
      nlinarith
    have hk24 : kappa24 + (gammaBJS (24 / 10) + kappa24) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa24 kappa2
      nlinarith
    have hk26 : kappa26 + (gammaBJS (26 / 10) + kappa26) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa26 kappa2
      nlinarith
    have hk28 : kappa28 + (gammaBJS (28 / 10) + kappa28) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa28 kappa2
      nlinarith
    have hk3 : kappa3 + (gammaBJS 3 + kappa3) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa3 kappa2
      nlinarith
    have htilde : xiTildeTermBJS c_seq ε (n + 2) (tauBJS c_seq ε (n + 1)) ≤
        tauPrimeBJS c_seq ε (n + 2) := by
      unfold xiTildeTermBJS tauPrimeBJS
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
      have hk_tilde : kappaTilde + (5 + 4 * ε) * ε ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
        unfold kappaTilde kappa2
        have hε2 : ε ^ 2 ≤ (1 / 74 : ℝ) * ε := by nlinarith
        nlinarith
      have h1 : tauBJS c_seq ε (n + 1) * (kappaTilde + (5 + 4 * ε) * ε) ≤
          tauPrimeBJS c_seq ε (n + 1) * (kappa2 + (gammaBJS 2 + kappa2) * ε) :=
        mul_le_mul ih hk_tilde (by unfold kappaTilde; positivity) (hprev_nn.trans ih)
      have h6 : 6 * (1 + ε) ≤ 8 * Real.exp 1 / 3 := by
        have := exp_one_gt_d9'
        linarith
      have h2 : 6 * (1 + ε) * (c_seq (n + 1)) ^ n ≤ (8 * Real.exp 1 / 3) * (c_seq (n + 1)) ^ n :=
        mul_le_mul_of_nonneg_right h6 hc1_nn
      linarith
    have hg3_le : gammaBJS 3 ≤ 4 * Real.exp 1 / 3 := by rw [gammaBJS_three]
    have hg_nn : ∀ s₀ : ℝ, 0 ≤ gammaBJS s₀ := fun s₀ => by unfold gammaBJS; split_ifs <;> positivity
    rw [tauBJS]
    split_ifs
    · refine max_le (hxi_le (by unfold kappa2; norm_num) (hg_nn _) le_rfl hg2_le)
        (max_le (hxi_le (by unfold kappa22; norm_num) (hg_nn _) hk22 hg22_le)
          (max_le (hxi_le (by unfold kappa24; norm_num) (hg_nn _) hk24 hg24_le)
            (max_le (hxi_le (by unfold kappa26; norm_num) (hg_nn _) hk26 hg26_le)
              (max_le (hxi_le (by unfold kappa28; norm_num) (hg_nn _) hk28 hg28_le)
                (hxi_le (by unfold kappa3; norm_num) (hg_nn _) hk3 hg3_le)))))
    · exact max_le (hxi_le (by unfold kappa3; norm_num) (hg_nn _) hk3 hg3_le) htilde

end LyapunovBounds

end

end BuchstabSwitching
end SphMS

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

section LyapunovBounds

private lemma r_bjs_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    kappa2 < kappa2 + (gammaBJS 2 + kappa2) * ε ∧
      kappa2 + (gammaBJS 2 + kappa2) * ε < 1 := by
  have hg2_pos : 0 < gammaBJS 2 := by rw [gammaBJS_two]; exact Real.exp_pos _
  have hk2_pos : 0 < kappa2 := by unfold kappa2; norm_num
  have hg2_lt : gammaBJS 2 < (12214028 / 10000000 : ℝ) := by
    rw [gammaBJS_two]; exact exp_one_fifth_lt
  constructor
  · nlinarith
  · unfold kappa2 at *; nlinarith

theorem tauPrimeBJS_nonneg {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hc : ∀ n, 1 ≤ n → 0 ≤ c_seq n) : ∀ n, 0 ≤ tauPrimeBJS c_seq ε n
  | 0 => le_rfl
  | 1 => by norm_num [tauPrimeBJS]
  | n + 2 => by
    have hprev := tauPrimeBJS_nonneg hε0 hc (n + 1)
    have hc1 : 0 ≤ c_seq (n + 1) := hc (n + 1) (by omega)
    have hc2 : 0 ≤ c_seq (n + 2) := hc (n + 2) (by omega)
    have hk2 : 0 ≤ kappa2 := by unfold kappa2; norm_num
    have hg2 : 0 ≤ gammaBJS 2 := by rw [gammaBJS_two]; exact (Real.exp_pos _).le
    have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    rw [tauPrimeBJS]
    positivity

theorem tauPrimeBJS_summable {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) : Summable (tauPrimeBJS c_seq ε) := by
  set r : ℝ := kappa2 + (gammaBJS 2 + kappa2) * ε
  obtain ⟨hkr, hr1⟩ := r_bjs_bounds hε0 hε
  have hr0 : 0 < r := lt_trans (by unfold kappa2; norm_num) hkr
  let d : ℕ → ℝ := fun n =>
    (8 * Real.exp 1 / 3) * kappa2 ^ n + 2 * (2 + ε) * kappa2 ^ (n + 1)
  have hd_sum : Summable d := by
    have hgeom : Summable (fun n : ℕ => kappa2 ^ n) :=
      summable_geometric_of_lt_one (by unfold kappa2; norm_num) (by unfold kappa2; norm_num)
    have h1 : Summable (fun n : ℕ => (8 * Real.exp 1 / 3) * kappa2 ^ n) := hgeom.mul_left _
    have h2 : Summable (fun n : ℕ => 2 * (2 + ε) * kappa2 ^ (n + 1)) := by
      have hshift : Summable (fun n : ℕ => kappa2 ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hgeom
      exact hshift.mul_left _
    exact h1.add h2
  have hrec : ∀ n : ℕ, tauPrimeBJS c_seq ε (n + 2) ≤ r * tauPrimeBJS c_seq ε (n + 1) + d n := by
    intro n
    rw [tauPrimeBJS]
    have hc1 : c_seq (n + 1) ^ n ≤ kappa2 ^ n :=
      pow_le_pow_left₀ (hc.1 (n + 1) (by omega)).1.le (hc.1 (n + 1) (by omega)).2 n
    have hc2 : c_seq (n + 2) ^ (n + 1) ≤ kappa2 ^ (n + 1) :=
      pow_le_pow_left₀ (hc.1 (n + 2) (by omega)).1.le (hc.1 (n + 2) (by omega)).2 (n + 1)
    have he : 0 ≤ 8 * Real.exp 1 / 3 := by positivity
    have h2e : 0 ≤ 2 * (2 + ε) := by linarith
    dsimp [d, r]
    nlinarith
  have hτ_nn : ∀ n, 0 ≤ tauPrimeBJS c_seq ε n :=
    tauPrimeBJS_nonneg hε0.le (fun k hk => (hc.1 k hk).1.le)
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, tauPrimeBJS c_seq ε n ≤
      (3 + ∑' n : ℕ, d n) / (1 - r) := by
    intro N
    have hsum_ineq : ∑ n ∈ Finset.range N, tauPrimeBJS c_seq ε n ≤
        3 + r * ∑ n ∈ Finset.range N, tauPrimeBJS c_seq ε n + ∑ n ∈ Finset.range N, d n := by
      rcases N with _ | _ | M
      · simp
      · simp only [Nat.zero_add, Finset.sum_range_one, tauPrimeBJS_zero]
        have h1 : 0 ≤ d 0 := by dsimp [d]; unfold kappa2; positivity
        positivity
      · have hsum_rec : ∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 2) ≤
            r * ∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 1) + ∑ n ∈ Finset.range M, d n := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun n _ => hrec n
        have hsub : ∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 1) ≤
            ∑ n ∈ Finset.range (M + 2), tauPrimeBJS c_seq ε n := by
          have h1 : ∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 1) ≤
              ∑ n ∈ Finset.range (M + 1), tauPrimeBJS c_seq ε (n + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => hτ_nn _)
          calc ∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 1)
              ≤ ∑ n ∈ Finset.range (M + 1), tauPrimeBJS c_seq ε (n + 1) := h1
            _ = (∑ n ∈ Finset.range (M + 1), tauPrimeBJS c_seq ε (n + 1)) +
                  tauPrimeBJS c_seq ε 0 := by rw [tauPrimeBJS_zero, add_zero]
            _ = ∑ n ∈ Finset.range (M + 2), tauPrimeBJS c_seq ε n := by
                rw [← Finset.sum_range_succ']
        have hsplit : ∑ n ∈ Finset.range (M + 2), tauPrimeBJS c_seq ε n =
            (∑ n ∈ Finset.range M, tauPrimeBJS c_seq ε (n + 2)) + 3 := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ', tauPrimeBJS_zero, tauPrimeBJS_one]
          ring
        have hmul := mul_le_mul_of_nonneg_left hsub hr0.le
        have hd_le : ∑ n ∈ Finset.range M, d n ≤ ∑ n ∈ Finset.range (M + 2), d n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun n _ _ => by dsimp [d]; unfold kappa2; positivity)
        linarith
    have hd_part : ∑ n ∈ Finset.range N, d n ≤ ∑' n : ℕ, d n :=
      hd_sum.sum_le_tsum (Finset.range N) (fun n _ => by unfold d kappa2; positivity)
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact summable_of_sum_range_le hτ_nn hbound

theorem tauBJS_summable {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) : Summable (tauBJS c_seq ε) :=
  Summable.of_nonneg_of_le (tauBJS_nonneg hε0.le (fun k hk => (hc.1 k hk).1.le))
    (tauBJS_le_tauPrimeBJS hε0 hε (fun k hk => (hc.1 k hk).1.le))
    (tauPrimeBJS_summable hε0 hε hc)

theorem tauBJS_odd_summable {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) : Summable (fun k : ℕ => tauBJS c_seq ε (2 * k + 1)) :=
  (tauBJS_summable hε0 hε hc).comp_injective fun _ _ h => by omega

theorem tauBJS_even_summable {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) : Summable (fun k : ℕ => tauBJS c_seq ε (2 * (k + 1))) :=
  (tauBJS_summable hε0 hε hc).comp_injective fun _ _ h => by omega

/-- BJS v6 upper-sieve Lyapunov constant `C₁(ε) = ∑_{k=0}^∞ τ_{2k+1}`. -/
def C1_bjs (c_seq : ℕ → ℝ) (ε : ℝ) : ℝ := ∑' k : ℕ, tauBJS c_seq ε (2 * k + 1)

/-- BJS v6 lower-sieve Lyapunov constant `C₂(ε) = ∑_{k=0}^∞ τ_{2(k+1)}`. -/
def C2_bjs (c_seq : ℕ → ℝ) (ε : ℝ) : ℝ := ∑' k : ℕ, tauBJS c_seq ε (2 * (k + 1))

/-- BJS v6 Lemma 14 ratio bound `J(k)`. -/
def J_bjs (ε : ℝ) (k : ℕ) : ℝ :=
  let r := kappa2 + (gammaBJS 2 + kappa2) * ε
  r + (8 * Real.exp 1 / 6) * (kappa2 / r) ^ (k - 2) +
    (2 * (2 + ε) / 3) * (kappa2 ^ (k - 1) / r ^ (k - 2))

theorem J_bjs_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (k : ℕ) :
    0 ≤ J_bjs ε k := by
  obtain ⟨hkr, _⟩ := r_bjs_bounds hε0 hε
  have hk2 : 0 ≤ kappa2 := by unfold kappa2; norm_num
  have hr : 0 < kappa2 + (gammaBJS 2 + kappa2) * ε := by linarith
  unfold J_bjs
  dsimp only
  positivity

theorem J_bjs_antitone {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    J_bjs ε m ≤ J_bjs ε k := by
  set r : ℝ := kappa2 + (gammaBJS 2 + kappa2) * ε
  obtain ⟨hkr, _⟩ := r_bjs_bounds hε0 hε
  have hk2 : 0 < kappa2 := by unfold kappa2; norm_num
  have hr0 : 0 < r := lt_trans hk2 hkr
  have hratio_le : kappa2 / r ≤ 1 := (div_le_one hr0).mpr hkr.le
  have hratio_nn : 0 ≤ kappa2 / r := div_nonneg hk2.le hr0.le
  have hpow1 : (kappa2 / r) ^ (m - 2) ≤ (kappa2 / r) ^ (k - 2) :=
    pow_le_pow_of_le_one hratio_nn hratio_le (by omega)
  have hrew : ∀ j : ℕ, 2 ≤ j → kappa2 ^ (j - 1) / r ^ (j - 2) = kappa2 * (kappa2 / r) ^ (j - 2) := by
    intro j hj
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ', div_pow]
    ring
  unfold J_bjs
  dsimp only [r]
  rw [hrew m (hk.trans hkm), hrew k hk]
  have hA : 0 ≤ 8 * Real.exp 1 / 6 := by positivity
  have hB : 0 ≤ 2 * (2 + ε) / 3 * kappa2 := by positivity
  nlinarith

private lemma tauPrimeBJS_ge_three_mul_r_pow {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hc : ∀ n, 1 ≤ n → 0 ≤ c_seq n) :
    ∀ k : ℕ, 1 ≤ k → 3 * (kappa2 + (gammaBJS 2 + kappa2) * ε) ^ (k - 1) ≤ tauPrimeBJS c_seq ε k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp [tauPrimeBJS_one]
  | succ m hm ih =>
    have hc1 : 0 ≤ c_seq (m + 1) := hc (m + 1) (by omega)
    have hm1 : 1 ≤ m := hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [tauPrimeBJS]
    have hpow : 3 * (kappa2 + (gammaBJS 2 + kappa2) * ε) ^ (j + 1 + 1 - 1) =
        (kappa2 + (gammaBJS 2 + kappa2) * ε) *
          (3 * (kappa2 + (gammaBJS 2 + kappa2) * ε) ^ (j + 1 - 1)) := by
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      ring
    have hr_nn : 0 ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      unfold kappa2; have := (gammaBJS_two ▸ Real.exp_pos (1 / 5 : ℝ)).le; positivity
    have hmul := mul_le_mul_of_nonneg_left ih hr_nn
    have hc_a : 0 ≤ c_seq (j + 1) := hc (j + 1) (by omega)
    have hc_b : 0 ≤ c_seq (j + 2) := hc (j + 2) (by omega)
    have hrem_nn : 0 ≤ (8 * Real.exp 1 / 3) * (c_seq (j + 1)) ^ j +
        2 * (2 + ε) * (c_seq (j + 2)) ^ (j + 1) := by positivity
    linarith

private lemma tauPrimeBJS_le_J_mul {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) {k : ℕ} (hk : 2 ≤ k) :
    tauPrimeBJS c_seq ε k ≤ J_bjs ε k * tauPrimeBJS c_seq ε (k - 1) := by
  set r : ℝ := kappa2 + (gammaBJS 2 + kappa2) * ε
  obtain ⟨hkr, _⟩ := r_bjs_bounds hε0 hε
  have hk2 : 0 < kappa2 := by unfold kappa2; norm_num
  have hr0 : 0 < r := lt_trans hk2 hkr
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [tauPrimeBJS, show n + 2 - 1 = n + 1 by omega]
  have hlb := tauPrimeBJS_ge_three_mul_r_pow hε0.le (fun j hj => (hc.1 j hj).1.le) (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hlb
  have hlb_pos : 0 < 3 * r ^ n := by positivity
  have hτ_pos : 0 < tauPrimeBJS c_seq ε (n + 1) := lt_of_lt_of_le hlb_pos hlb
  have hc1 : (c_seq (n + 1)) ^ n ≤ kappa2 ^ n :=
    pow_le_pow_left₀ (hc.1 (n + 1) (by omega)).1.le (hc.1 (n + 1) (by omega)).2 n
  have hc2 : (c_seq (n + 2)) ^ (n + 1) ≤ kappa2 ^ (n + 1) :=
    pow_le_pow_left₀ (hc.1 (n + 2) (by omega)).1.le (hc.1 (n + 2) (by omega)).2 (n + 1)
  have hA : (8 * Real.exp 1 / 3) * (c_seq (n + 1)) ^ n ≤
      (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n * tauPrimeBJS c_seq ε (n + 1) := by
    have h1 : (8 * Real.exp 1 / 3) * (c_seq (n + 1)) ^ n ≤ (8 * Real.exp 1 / 3) * kappa2 ^ n :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    have h2 : (8 * Real.exp 1 / 3) * kappa2 ^ n ≤ (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n * (3 * r ^ n) := by
      have hrn : r ^ n ≠ 0 := (pow_pos hr0 n).ne'
      have heq : (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n * (3 * r ^ n) =
          (4 * Real.exp 1) * kappa2 ^ n := by
        rw [div_pow]; field_simp [hrn]; ring
      rw [heq]
      have h4 : 8 * Real.exp 1 / 3 ≤ 4 * Real.exp 1 := by
        linarith [Real.exp_pos 1]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have h3 : (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n * (3 * r ^ n) ≤
        (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n * tauPrimeBJS c_seq ε (n + 1) :=
      mul_le_mul_of_nonneg_left hlb (by positivity)
    exact h1.trans (h2.trans h3)
  have hB : 2 * (2 + ε) * (c_seq (n + 2)) ^ (n + 1) ≤
      (2 * (2 + ε) / 3) * (kappa2 ^ (n + 1) / r ^ n) * tauPrimeBJS c_seq ε (n + 1) := by
    have h1 : 2 * (2 + ε) * (c_seq (n + 2)) ^ (n + 1) ≤ 2 * (2 + ε) * kappa2 ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h2 : 2 * (2 + ε) * kappa2 ^ (n + 1) =
        (2 * (2 + ε) / 3) * (kappa2 ^ (n + 1) / r ^ n) * (3 * r ^ n) := by
      have hrn : r ^ n ≠ 0 := (pow_pos hr0 n).ne'
      field_simp [hrn]
    have h3 : (2 * (2 + ε) / 3) * (kappa2 ^ (n + 1) / r ^ n) * (3 * r ^ n) ≤
        (2 * (2 + ε) / 3) * (kappa2 ^ (n + 1) / r ^ n) * tauPrimeBJS c_seq ε (n + 1) :=
      mul_le_mul_of_nonneg_left hlb (by positivity)
    linarith
  have hJ_eq : J_bjs ε (n + 2) =
      r + (8 * Real.exp 1 / 6) * (kappa2 / r) ^ n +
        (2 * (2 + ε) / 3) * (kappa2 ^ (n + 1) / r ^ n) := by
    unfold J_bjs
    simp only [Nat.add_sub_cancel]
    rfl
  rw [hJ_eq]
  linarith

private lemma tauPrimeBJS_shift_le_J_pow {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) {K : ℕ} (hK : 2 ≤ K) :
    ∀ j : ℕ, tauPrimeBJS c_seq ε (K + j) ≤ (J_bjs ε K) ^ (j + 1) * tauPrimeBJS c_seq ε (K - 1) := by
  intro j
  induction j with
  | zero =>
    simpa using tauPrimeBJS_le_J_mul hε0 hε hc hK
  | succ j ih =>
    have hstep := tauPrimeBJS_le_J_mul hε0 hε hc (by omega : 2 ≤ K + j + 1)
    rw [show K + j + 1 - 1 = K + j by omega] at hstep
    have hJ_le : J_bjs ε (K + j + 1) ≤ J_bjs ε K := J_bjs_antitone hε0 hε hK (by omega)
    have hτ_nn : 0 ≤ tauPrimeBJS c_seq ε (K + j) :=
      tauPrimeBJS_nonneg hε0.le (fun m hm => (hc.1 m hm).1.le) (K + j)
    have hJ_nn : 0 ≤ J_bjs ε K := J_bjs_nonneg hε0 hε K
    calc tauPrimeBJS c_seq ε (K + (j + 1))
        = tauPrimeBJS c_seq ε (K + j + 1) := by ring_nf
      _ ≤ J_bjs ε (K + j + 1) * tauPrimeBJS c_seq ε (K + j) := hstep
      _ ≤ J_bjs ε K * tauPrimeBJS c_seq ε (K + j) := mul_le_mul_of_nonneg_right hJ_le hτ_nn
      _ ≤ J_bjs ε K * ((J_bjs ε K) ^ (j + 1) * tauPrimeBJS c_seq ε (K - 1)) :=
          mul_le_mul_of_nonneg_left ih hJ_nn
      _ = (J_bjs ε K) ^ (j + 1 + 1) * tauPrimeBJS c_seq ε (K - 1) := by rw [pow_succ']; ring

/-- **BJS v6 Lemma 14 (upper-sieve tail bound)**:
For `0 < ε ≤ 1 / 74`, `k_o ≥ 1`, and `J_bjs ε (2 * k_o + 1) < 1`,
`C1_bjs c_seq ε ≤ ∑_{k < k_o} τ_{2k+1} + τ'_{2 k_o} * ∑' n, J(2 k_o + 1)^(2n + 1)`. -/
theorem C1_bjs_le_tail {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) {k_o : ℕ} (hk_o : 1 ≤ k_o)
    (hJ : J_bjs ε (2 * k_o + 1) < 1) :
    C1_bjs c_seq ε ≤
      (∑ k ∈ Finset.range k_o, tauBJS c_seq ε (2 * k + 1)) +
        tauPrimeBJS c_seq ε (2 * k_o) * ∑' n : ℕ, (J_bjs ε (2 * k_o + 1)) ^ (2 * n + 1) := by
  have hsum := tauBJS_odd_summable hε0 hε hc
  rw [C1_bjs, ← hsum.sum_add_tsum_nat_add k_o]
  gcongr
  set J := J_bjs ε (2 * k_o + 1)
  have hJ_nn : 0 ≤ J := J_bjs_nonneg hε0 hε _
  have hJ2_lt : J ^ 2 < 1 := by nlinarith
  have hgeom_odd : Summable (fun n : ℕ => J ^ (2 * n + 1)) := by
    have hg : Summable (fun n : ℕ => (J ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg J) hJ2_lt
    have hmul : Summable (fun n : ℕ => J * (J ^ 2) ^ n) := hg.mul_left J
    refine hmul.congr fun n => ?_
    rw [pow_add, pow_one, pow_mul]; ring
  have htail_sum : Summable (fun n : ℕ => tauBJS c_seq ε (2 * (n + k_o) + 1)) :=
    (summable_nat_add_iff k_o).mpr hsum
  have hterm : ∀ n : ℕ,
      tauBJS c_seq ε (2 * (n + k_o) + 1) ≤ tauPrimeBJS c_seq ε (2 * k_o) * J ^ (2 * n + 1) := by
    intro n
    have h1 := tauBJS_le_tauPrimeBJS hε0 hε (fun m hm => (hc.1 m hm).1.le) (2 * (n + k_o) + 1)
    have h2 := tauPrimeBJS_shift_le_J_pow hε0 hε hc (K := 2 * k_o + 1) (by omega) (2 * n)
    rw [show 2 * k_o + 1 + 2 * n = 2 * (n + k_o) + 1 by ring,
      show 2 * k_o + 1 - 1 = 2 * k_o by omega] at h2
    linarith
  calc ∑' n : ℕ, tauBJS c_seq ε (2 * (n + k_o) + 1)
      ≤ ∑' n : ℕ, (tauPrimeBJS c_seq ε (2 * k_o) * J ^ (2 * n + 1)) :=
        htail_sum.tsum_le_tsum hterm (hgeom_odd.mul_left _)
    _ = tauPrimeBJS c_seq ε (2 * k_o) * ∑' n : ℕ, J ^ (2 * n + 1) := tsum_mul_left

/-- **BJS v6 Lemma 14 (lower-sieve tail bound)**:
For `0 < ε ≤ 1 / 74`, `k_e ≥ 1`, and `J_bjs ε (2 * k_e + 2) < 1`,
`C2_bjs c_seq ε ≤ ∑_{k < k_e} τ_{2(k+1)} + τ'_{2 k_e + 1} * ∑' n, J(2 k_e + 2)^(2n + 1)`. -/
theorem C2_bjs_le_tail {c_seq : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (hc : ValidDecaySeq c_seq) {k_e : ℕ} (hk_e : 1 ≤ k_e)
    (hJ : J_bjs ε (2 * k_e + 2) < 1) :
    C2_bjs c_seq ε ≤
      (∑ k ∈ Finset.range k_e, tauBJS c_seq ε (2 * (k + 1))) +
        tauPrimeBJS c_seq ε (2 * k_e + 1) * ∑' n : ℕ, (J_bjs ε (2 * k_e + 2)) ^ (2 * n + 1) := by
  have hsum := tauBJS_even_summable hε0 hε hc
  rw [C2_bjs, ← hsum.sum_add_tsum_nat_add k_e]
  gcongr
  set J := J_bjs ε (2 * k_e + 2)
  have hJ_nn : 0 ≤ J := J_bjs_nonneg hε0 hε _
  have hJ2_lt : J ^ 2 < 1 := by nlinarith
  have hgeom_odd : Summable (fun n : ℕ => J ^ (2 * n + 1)) := by
    have hg : Summable (fun n : ℕ => (J ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg J) hJ2_lt
    have hmul : Summable (fun n : ℕ => J * (J ^ 2) ^ n) := hg.mul_left J
    refine hmul.congr fun n => ?_
    rw [pow_add, pow_one, pow_mul]; ring
  have htail_sum : Summable (fun n : ℕ => tauBJS c_seq ε (2 * (n + k_e + 1))) :=
    (summable_nat_add_iff k_e).mpr hsum
  have hterm : ∀ n : ℕ,
      tauBJS c_seq ε (2 * (n + k_e + 1)) ≤ tauPrimeBJS c_seq ε (2 * k_e + 1) * J ^ (2 * n + 1) := by
    intro n
    have h1 := tauBJS_le_tauPrimeBJS hε0 hε (fun m hm => (hc.1 m hm).1.le) (2 * (n + k_e + 1))
    have h2 := tauPrimeBJS_shift_le_J_pow hε0 hε hc (K := 2 * k_e + 2) (by omega) (2 * n)
    rw [show 2 * k_e + 2 + 2 * n = 2 * (n + k_e + 1) by ring,
      show 2 * k_e + 2 - 1 = 2 * k_e + 1 by omega] at h2
    linarith
  calc ∑' n : ℕ, tauBJS c_seq ε (2 * (n + k_e + 1))
      ≤ ∑' n : ℕ, (tauPrimeBJS c_seq ε (2 * k_e + 1) * J ^ (2 * n + 1)) :=
        htail_sum.tsum_le_tsum hterm (hgeom_odd.mul_left _)
    _ = tauPrimeBJS c_seq ε (2 * k_e + 1) * ∑' n : ℕ, J ^ (2 * n + 1) := tsum_mul_left

end LyapunovBounds

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Selberg's `Λ²` Quadratic Upper-Bound Sieve

Proves Selberg's non-negative quadratic upper bound over an arbitrary finite modulus
support `D` with `1 ∈ D` and `lam 1 = 1`, expanding the square into `Nat.lcm` divisibility
congruences over `ℚ`.
-/

namespace BuchstabSwitching

/-- Pointwise and summed Selberg `Λ²` quadratic upper-bound sieve over `ℚ`. -/
theorem selberg_lambda_sq_upper_sieve (I D : Finset ℕ) (lam a : ℕ → ℚ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) (ha : ∀ n ∈ I, 0 ≤ a n) :
    let unsieved : ℕ → Prop := fun n => ∀ d ∈ D, d ∣ n → d = 1
    ∑ n ∈ I.filter unsieved, a n ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n := by
  dsimp only
  set unsieved : ℕ → Prop := fun n => ∀ d ∈ D, d ∣ n → d = 1
  set S : ℕ → ℚ := fun n => ∑ d ∈ D.filter (fun d => d ∣ n), lam d
  have hpoint : ∀ n ∈ I, (if unsieved n then a n else 0) ≤ a n * (S n) ^ 2 := by
    intro n hn
    by_cases hCn : unsieved n
    · have hfilt : D.filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdn⟩
          exact hCn d hdD hdn
        · rintro rfl
          exact ⟨h1D, one_dvd n⟩
      have hSn : S n = 1 := by
        simp only [S, hfilt, Finset.sum_singleton, hlam1]
      rw [if_pos hCn, hSn, one_pow, mul_one]
    · simp only [hCn, ↓reduceIte]
      exact mul_nonneg (ha n hn) (sq_nonneg (S n))
  have hle : ∑ n ∈ I.filter unsieved, a n ≤ ∑ n ∈ I, a n * (S n) ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum hpoint
  have hexpand : ∑ n ∈ I, a n * (S n) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n := by
    have hinner : ∀ n ∈ I, a n * (S n) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ * a n else 0 := by
      intro n _
      have hS_if : S n = ∑ d ∈ D, if d ∣ n then lam d else 0 := by
        simp only [S, Finset.sum_filter]
      rw [sq, hS_if, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases h₁ : d₁ ∣ n <;> by_cases h₂ : d₂ ∣ n <;> simp [h₁, h₂] <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  exact hle.trans_eq hexpand

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Selberg `Λ²` Weights, Support `D_xi`, and Normalizer `selbergJ`

Lifts Selberg's `Λ²` quadratic upper-bound sieve to `ℝ`, defines Selberg's optimal weights
`selbergLam` and normalizer `selbergJ` over a finite prime set `P` and modulus bound `ξ`,
and proves structural lemmas together with `|λ_d| ≤ 1`.
-/

namespace BuchstabSwitching

/-! ### Real Selberg `Λ²` Upper-Bound Sieve -/

/-- Pointwise and summed Selberg `Λ²` quadratic upper-bound sieve over `ℝ`. -/
theorem selberg_lambda_sq_upper_sieve_real (I D : Finset ℕ) (lam a : ℕ → ℝ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) (ha : ∀ n ∈ I, 0 ≤ a n) :
    let unsieved : ℕ → Prop := fun n => ∀ d ∈ D, d ∣ n → d = 1
    ∑ n ∈ I.filter unsieved, a n ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n := by
  dsimp only
  set unsieved : ℕ → Prop := fun n => ∀ d ∈ D, d ∣ n → d = 1
  set S : ℕ → ℝ := fun n => ∑ d ∈ D.filter (fun d => d ∣ n), lam d
  have hpoint : ∀ n ∈ I, (if unsieved n then a n else 0) ≤ a n * (S n) ^ 2 := by
    intro n hn
    by_cases hCn : unsieved n
    · have hfilt : D.filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hdn⟩
          exact hCn d hdD hdn
        · rintro rfl
          exact ⟨h1D, one_dvd n⟩
      have hSn : S n = 1 := by
        simp only [S, hfilt, Finset.sum_singleton, hlam1]
      simp only [hCn, ↓reduceIte, hSn, one_pow, mul_one, le_rfl]
    · simp only [hCn, ↓reduceIte]
      exact mul_nonneg (ha n hn) (sq_nonneg (S n))
  have hle : ∑ n ∈ I.filter unsieved, a n ≤ ∑ n ∈ I, a n * (S n) ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum hpoint
  have hexpand : ∑ n ∈ I, a n * (S n) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ n ∈ I.filter (fun n => Nat.lcm d₁ d₂ ∣ n), a n := by
    have hinner : ∀ n ∈ I, a n * (S n) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ * a n else 0 := by
      intro n _
      have hS_if : S n = ∑ d ∈ D, if d ∣ n then lam d else 0 := by
        simp only [S, Finset.sum_filter]
      rw [sq, hS_if, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases h₁ : d₁ ∣ n <;> by_cases h₂ : d₂ ∣ n <;> simp [h₁, h₂, mul_comm, mul_left_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  exact hle.trans_eq hexpand

/-! ### Core Selberg Sieve Definitions -/

/-- Selberg multiplicative weight `h(d) = ∏_{p ∣ d} g(p) / (1 - g(p))` on prime factors. -/
noncomputable def selbergH (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (g p / (1 - g p))

/-- Multiplicative extension of `g` to squarefree numbers via `∏_{p ∣ d} g(p)`. -/
noncomputable def gProd (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, g p

/-- Squarefree divisor support `D(P, ξ)` consisting of products of subsets of `P` at most `ξ`. -/
def D_xi (P : Finset ℕ) (xi : ℕ) : Finset ℕ :=
  (P.powerset.image (fun S => ∏ p ∈ S, p)).filter (· ≤ xi)

/-- Selberg normalizer `J(P, ξ) = ∑_{d ∈ D(P, ξ)} h(d)`. -/
noncomputable def selbergJ (g : ℕ → ℝ) (P : Finset ℕ) (xi : ℕ) : ℝ :=
  ∑ d ∈ D_xi P xi, selbergH g d

/-- Selberg optimal `Λ²` sieve weight `λ_d`. -/
noncomputable def selbergLam (g : ℕ → ℝ) (P : Finset ℕ) (xi d : ℕ) : ℝ :=
  if d ∈ D_xi P xi then
    ((ArithmeticFunction.moebius d : ℝ) /
      ((∏ p ∈ d.primeFactors, (1 - g p)) * selbergJ g P xi)) *
      ∑ k ∈ (D_xi P (xi / d)).filter (Nat.Coprime · d), selbergH g k
  else 0

/-! ### Structural Lemmas for `D_xi`, `selbergH`, `gProd`, and `selbergJ` -/

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_union]
  constructor
  · rintro ⟨hp, hpdvd, _⟩
    have hmul : p ∣ a * b := hpdvd.trans (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hmul with hpa | hpb
    · exact Or.inl ⟨hp, hpa, ha⟩
    · exact Or.inr ⟨hp, hpb, hb⟩
  · rintro (⟨hp, hpa, _⟩ | ⟨hp, hpb, _⟩)
    · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b), hlcm⟩
    · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b), hlcm⟩

lemma mem_D_xi_iff (P : Finset ℕ) (xi d : ℕ) :
    d ∈ D_xi P xi ↔ (∃ S ⊆ P, ∏ p ∈ S, p = d) ∧ d ≤ xi := by
  simp [D_xi]

lemma pos_of_mem_D_xi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d : ℕ}
    (hd : d ∈ D_xi P xi) : 0 < d := by
  rcases (mem_D_xi_iff P xi d).mp hd with ⟨⟨S, hSP, rfl⟩, _⟩
  exact Finset.prod_pos fun p hp => (hP p (hSP hp)).pos

lemma ne_zero_of_mem_D_xi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d : ℕ}
    (hd : d ∈ D_xi P xi) : d ≠ 0 :=
  (pos_of_mem_D_xi hP hd).ne'

lemma squarefree_of_mem_D_xi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d : ℕ}
    (hd : d ∈ D_xi P xi) : Squarefree d := by
  rcases (mem_D_xi_iff P xi d).mp hd with ⟨⟨S, hSP, rfl⟩, _⟩
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (hSP hp)
  simpa [Nat.primeFactors_prod hS] using Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)

lemma primeFactors_subset_of_mem_D_xi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d : ℕ}
    (hd : d ∈ D_xi P xi) : d.primeFactors ⊆ P := by
  rcases (mem_D_xi_iff P xi d).mp hd with ⟨⟨S, hSP, rfl⟩, _⟩
  rw [Nat.primeFactors_prod (fun p hp => hP p (hSP hp))]
  exact hSP

lemma mem_D_xi_iff_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d : ℕ} :
    d ∈ D_xi P xi ↔ Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ xi := by
  constructor
  · intro hd
    exact ⟨squarefree_of_mem_D_xi hP hd, primeFactors_subset_of_mem_D_xi hP hd,
      ((mem_D_xi_iff P xi d).mp hd).2⟩
  · rintro ⟨hd_sq, hd_sub, hd_le⟩
    refine (mem_D_xi_iff P xi d).mpr ⟨⟨d.primeFactors, hd_sub, ?_⟩, hd_le⟩
    exact Nat.prod_primeFactors_of_squarefree hd_sq

lemma one_mem_D_xi (P : Finset ℕ) {xi : ℕ} (hxi : 1 ≤ xi) : 1 ∈ D_xi P xi :=
  (mem_D_xi_iff P xi 1).mpr ⟨⟨∅, Finset.empty_subset P, Finset.prod_empty⟩, hxi⟩

lemma D_xi_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : D_xi P 0 = ∅ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  have hpos := pos_of_mem_D_xi hP hd
  have hle := ((mem_D_xi_iff P 0 d).mp hd).2
  omega

lemma D_xi_mono_xi (P : Finset ℕ) {xi₁ xi₂ : ℕ} (h : xi₁ ≤ xi₂) :
    D_xi P xi₁ ⊆ D_xi P xi₂ := by
  intro d hd
  rcases (mem_D_xi_iff P xi₁ d).mp hd with ⟨hS, hle⟩
  exact (mem_D_xi_iff P xi₂ d).mpr ⟨hS, hle.trans h⟩

lemma D_xi_mono_P {P₁ P₂ : Finset ℕ} (h : P₁ ⊆ P₂) (xi : ℕ) :
    D_xi P₁ xi ⊆ D_xi P₂ xi := by
  intro d hd
  rcases (mem_D_xi_iff P₁ xi d).mp hd with ⟨⟨S, hS, rfl⟩, hle⟩
  exact (mem_D_xi_iff P₂ xi _).mpr ⟨⟨S, hS.trans h, rfl⟩, hle⟩

lemma mem_D_xi_of_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d t : ℕ}
    (hd : d ∈ D_xi P xi) (htd : t ∣ d) : t ∈ D_xi P xi := by
  rcases (mem_D_xi_iff_squarefree hP).mp hd with ⟨hd_sq, hd_sub, hd_le⟩
  have hd_pos := pos_of_mem_D_xi hP hd
  have ht_sq : Squarefree t := hd_sq.squarefree_of_dvd htd
  have ht_sub : t.primeFactors ⊆ P :=
    (Nat.primeFactors_mono htd hd_pos.ne').trans hd_sub
  have ht_le : t ≤ xi := (Nat.le_of_dvd hd_pos htd).trans hd_le
  exact (mem_D_xi_iff_squarefree hP).mpr ⟨ht_sq, ht_sub, ht_le⟩

lemma mul_mem_D_xi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi a b : ℕ}
    (ha : a ∈ D_xi P xi) (hb : b ∈ D_xi P xi) (hab : Nat.Coprime a b) (hle : a * b ≤ xi) :
    a * b ∈ D_xi P xi := by
  rcases (mem_D_xi_iff_squarefree hP).mp ha with ⟨ha_sq, ha_sub, _⟩
  rcases (mem_D_xi_iff_squarefree hP).mp hb with ⟨hb_sq, hb_sub, _⟩
  refine (mem_D_xi_iff_squarefree hP).mpr ⟨?_, ?_, hle⟩
  · exact (Nat.squarefree_mul hab).mpr ⟨ha_sq, hb_sq⟩
  · rw [Nat.primeFactors_mul ha_sq.ne_zero hb_sq.ne_zero]
    exact Finset.union_subset ha_sub hb_sub

lemma lcm_mem_D_xi_sq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {xi d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ D_xi P xi) (hd₂ : d₂ ∈ D_xi P xi) :
    Nat.lcm d₁ d₂ ∈ D_xi P (xi ^ 2) := by
  rcases (mem_D_xi_iff_squarefree hP).mp hd₁ with ⟨hd₁_sq, hd₁_sub, hd₁_le⟩
  rcases (mem_D_xi_iff_squarefree hP).mp hd₂ with ⟨hd₂_sq, hd₂_sub, hd₂_le⟩
  have hd₁_pos := pos_of_mem_D_xi hP hd₁
  have hd₂_pos := pos_of_mem_D_xi hP hd₂
  have hS : d₁.primeFactors ∪ d₂.primeFactors ⊆ P := Finset.union_subset hd₁_sub hd₂_sub
  have hprod : ∏ p ∈ (d₁.primeFactors ∪ d₂.primeFactors), p = Nat.lcm d₁ d₂ := by
    have h1 : Squarefree (∏ p ∈ (d₁.primeFactors ∪ d₂.primeFactors), p) := by
      have hpr : ∀ p ∈ d₁.primeFactors ∪ d₂.primeFactors, p.Prime := fun p hp => hP p (hS hp)
      simpa [Nat.primeFactors_prod hpr] using
        Nat.squarefree_prod_primeFactors (∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, p)
    have h2 : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have h_or : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [sq] using hpp
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero)
        (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')] at h_or
      have hfac := h_or p
      rw [hp.factorization_pow, Nat.factorization_lcm hd₁_pos.ne' hd₂_pos.ne',
        Finsupp.sup_apply] at hfac
      simp only [Finsupp.single_eq_same] at hfac
      have h1_le : d₁.factorization p ≤ 1 := hd₁_sq.natFactorization_le_one p
      have h2_le : d₂.factorization p ≤ 1 := hd₂_sq.natFactorization_le_one p
      omega
    have hpf1 : (∏ p ∈ (d₁.primeFactors ∪ d₂.primeFactors), p).primeFactors =
        d₁.primeFactors ∪ d₂.primeFactors :=
      Nat.primeFactors_prod (fun p hp => hP p (hS hp))
    have hpf2 : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors :=
      primeFactors_lcm hd₁_pos.ne' hd₂_pos.ne'
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, hpf1, hpf2]
  refine (mem_D_xi_iff P (xi ^ 2) (Nat.lcm d₁ d₂)).mpr
    ⟨⟨d₁.primeFactors ∪ d₂.primeFactors, hS, hprod⟩, ?_⟩
  have hle_mul : Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
    Nat.le_of_dvd (Nat.mul_pos hd₁_pos hd₂_pos) (Nat.lcm_dvd_mul d₁ d₂)
  calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ := hle_mul
    _ ≤ xi * xi := Nat.mul_le_mul hd₁_le hd₂_le
    _ = xi ^ 2 := (sq xi).symm

lemma selbergH_one (g : ℕ → ℝ) : selbergH g 1 = 1 := by
  simp [selbergH]

lemma gProd_one (g : ℕ → ℝ) : gProd g 1 = 1 := by
  simp [gProd]

lemma selbergH_pos {P : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {d : ℕ} (hd : d.primeFactors ⊆ P) : 0 < selbergH g d := by
  refine Finset.prod_pos fun p hp => ?_
  rcases hg p (hd hp) with ⟨hg0, hg1⟩
  exact div_pos hg0 (sub_pos.mpr hg1)

lemma selbergH_nonneg {P : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {d : ℕ} (hd : d.primeFactors ⊆ P) : 0 ≤ selbergH g d :=
  (selbergH_pos hg hd).le

lemma selbergH_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    selbergH g (a * b) = selbergH g a * selbergH g b := by
  unfold selbergH
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma gProd_pos {P : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {d : ℕ} (hd : d.primeFactors ⊆ P) : 0 < gProd g d :=
  Finset.prod_pos fun p hp => (hg p (hd hp)).1

lemma gProd_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    gProd g (a * b) = gProd g a * gProd g b := by
  unfold gProd
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma gProd_lcm_mul_gcd (g : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gProd g (Nat.lcm a b) * gProd g (Nat.gcd a b) = gProd g a * gProd g b := by
  unfold gProd
  rw [primeFactors_lcm ha hb, Nat.primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

lemma selbergJ_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    selbergJ g P 0 = 0 := by
  simp [selbergJ, D_xi_zero hP]

lemma selbergJ_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (xi : ℕ) :
    0 ≤ selbergJ g P xi := by
  refine Finset.sum_nonneg fun d hd => ?_
  exact selbergH_nonneg hg (primeFactors_subset_of_mem_D_xi hP hd)

/-- Positivity lower bound `1 ≤ selbergJ g P xi` whenever `1 ≤ xi`. -/
theorem selbergJ_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {xi : ℕ} (hxi : 1 ≤ xi) :
    1 ≤ selbergJ g P xi := by
  have h1 : 1 ∈ D_xi P xi := one_mem_D_xi P hxi
  have hle : selbergH g 1 ≤ ∑ d ∈ D_xi P xi, selbergH g d :=
    Finset.single_le_sum (fun d hd => selbergH_nonneg hg (primeFactors_subset_of_mem_D_xi hP hd)) h1
  simpa [selbergJ, selbergH_one] using hle

/-- Normalization `selbergLam g P xi 1 = 1` whenever `1 ≤ xi`. -/
theorem selbergLam_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {xi : ℕ} (hxi : 1 ≤ xi) :
    selbergLam g P xi 1 = 1 := by
  have h1 : 1 ∈ D_xi P xi := one_mem_D_xi P hxi
  have hJ : 0 < selbergJ g P xi := lt_of_lt_of_le zero_lt_one (selbergJ_pos hP hg hxi)
  have hfilt : (D_xi P (xi / 1)).filter (Nat.Coprime · 1) = D_xi P xi := by
    ext k
    simp [Nat.div_one]
  have hJne : selbergJ g P xi ≠ 0 := hJ.ne'
  unfold selbergLam
  simp only [h1, ↓reduceIte, hfilt, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    Nat.primeFactors_one, Finset.prod_empty, one_mul]
  change (1 / selbergJ g P xi) * selbergJ g P xi = 1
  exact one_div_mul_cancel hJne

/-! ### Weight Bound `|λ_d| ≤ 1` -/

lemma prod_inv_one_sub_eq_sum_selbergH {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {d : ℕ} (hd : d.primeFactors ⊆ P) :
    1 / (∏ p ∈ d.primeFactors, (1 - g p)) =
      ∑ S ∈ d.primeFactors.powerset, selbergH g (∏ p ∈ S, p) := by
  have h1 : ∀ p ∈ d.primeFactors, 1 / (1 - g p) = 1 + g p / (1 - g p) := by
    intro p hp
    have hne : 1 - g p ≠ 0 := (sub_pos.mpr (hg p (hd hp)).2).ne'
    field_simp [hne]
    ring
  rw [one_div, ← Finset.prod_inv_distrib]
  have hprod : (∏ p ∈ d.primeFactors, (1 - g p)⁻¹) =
      ∏ p ∈ d.primeFactors, (1 + g p / (1 - g p)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simpa [one_div] using h1 p hp
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_sub : S ⊆ P := (Finset.mem_powerset.mp hS).trans hd
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS_sub hp)
  simp [selbergH, Nat.primeFactors_prod hS_pr]

/-- Pointwise bound `|selbergLam g P xi d| ≤ 1`. -/
theorem abs_selbergLam_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (xi d : ℕ) :
    |selbergLam g P xi d| ≤ 1 := by
  by_cases hd : d ∈ D_xi P xi
  · have hd_pos := pos_of_mem_D_xi hP hd
    have hd_sq := squarefree_of_mem_D_xi hP hd
    have hd_sub := primeFactors_subset_of_mem_D_xi hP hd
    have hd_le : d ≤ xi := ((mem_D_xi_iff P xi d).mp hd).2
    have hxi : 1 ≤ xi := hd_pos.trans_le hd_le
    have hJ : 0 < selbergJ g P xi := lt_of_lt_of_le zero_lt_one (selbergJ_pos hP hg hxi)
    have hV : 0 < ∏ p ∈ d.primeFactors, (1 - g p) :=
      Finset.prod_pos fun p hp => sub_pos.mpr (hg p (hd_sub hp)).2
    set K := (D_xi P (xi / d)).filter (Nat.Coprime · d)
    have hK_nonneg : 0 ≤ ∑ k ∈ K, selbergH g k := by
      refine Finset.sum_nonneg fun k hk => ?_
      exact selbergH_nonneg hg (primeFactors_subset_of_mem_D_xi hP (Finset.mem_filter.mp hk).1)
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have hm := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast hm
    have habs : |selbergLam g P xi d| =
        (|(ArithmeticFunction.moebius d : ℝ)| / ((∏ p ∈ d.primeFactors, (1 - g p)) * selbergJ g P xi)) *
          ∑ k ∈ K, selbergH g k := by
      unfold selbergLam
      simp only [hd, ↓reduceIte]
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hV hJ), abs_of_nonneg hK_nonneg]
    have hle1 : |selbergLam g P xi d| ≤
        (1 / ((∏ p ∈ d.primeFactors, (1 - g p)) * selbergJ g P xi)) * ∑ k ∈ K, selbergH g k := by
      rw [habs]
      gcongr
    have hsum_bound : (1 / ∏ p ∈ d.primeFactors, (1 - g p)) * ∑ k ∈ K, selbergH g k ≤
        selbergJ g P xi := by
      rw [prod_inv_one_sub_eq_sum_selbergH hP hg hd_sub, Finset.sum_mul]
      have hterm : ∑ S ∈ d.primeFactors.powerset, selbergH g (∏ p ∈ S, p) * ∑ k ∈ K, selbergH g k =
          ∑ p ∈ d.primeFactors.powerset ×ˢ K, selbergH g ((∏ q ∈ p.1, q) * p.2) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun ⟨S, k⟩ hp => ?_
        rcases Finset.mem_product.mp hp with ⟨hS, hk⟩
        have hS_sub : S ⊆ P := (Finset.mem_powerset.mp hS).trans hd_sub
        have hkD : k ∈ D_xi P (xi / d) := (Finset.mem_filter.mp hk).1
        have hkd : Nat.Coprime k d := (Finset.mem_filter.mp hk).2
        have hS_dvd : (∏ q ∈ S, q) ∣ d := by
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
          exact Finset.prod_dvd_prod_of_subset S d.primeFactors _ (Finset.mem_powerset.mp hS)
        have hcop : Nat.Coprime (∏ q ∈ S, q) k := hkd.symm.coprime_dvd_left hS_dvd
        have hS_ne : (∏ q ∈ S, q) ≠ 0 :=
          (Finset.prod_pos fun q hq => (hP q (hS_sub hq)).pos).ne'
        have hk_ne : k ≠ 0 := ne_zero_of_mem_D_xi hP hkD
        rw [← selbergH_mul_of_coprime g hcop hS_ne hk_ne]
      rw [hterm]
      set f : Finset ℕ × ℕ → ℕ := fun p => (∏ q ∈ p.1, q) * p.2
      have hf_maps : ∀ p ∈ d.primeFactors.powerset ×ˢ K, f p ∈ D_xi P xi := by
        rintro ⟨S, k⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hS, hk⟩
        have hkD : k ∈ D_xi P (xi / d) := (Finset.mem_filter.mp hk).1
        have hkd : Nat.Coprime k d := (Finset.mem_filter.mp hk).2
        have hS_dvd : (∏ q ∈ S, q) ∣ d := by
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
          exact Finset.prod_dvd_prod_of_subset S d.primeFactors _ (Finset.mem_powerset.mp hS)
        have hS_mem : (∏ q ∈ S, q) ∈ D_xi P xi := mem_D_xi_of_dvd hP hd hS_dvd
        have hk_mem : k ∈ D_xi P xi := D_xi_mono_xi P (Nat.div_le_self xi d) hkD
        have hcop : Nat.Coprime (∏ q ∈ S, q) k := hkd.symm.coprime_dvd_left hS_dvd
        have hS_le : (∏ q ∈ S, q) ≤ d := Nat.le_of_dvd hd_pos hS_dvd
        have hk_le : k ≤ xi / d := ((mem_D_xi_iff P (xi / d) k).mp hkD).2
        have hmul_le : (∏ q ∈ S, q) * k ≤ xi :=
          (Nat.mul_le_mul_right k hS_le).trans ((Nat.mul_le_mul_left d hk_le).trans (Nat.mul_div_le xi d))
        exact mul_mem_D_xi hP hS_mem hk_mem hcop hmul_le
      have hf_inj : Set.InjOn f (d.primeFactors.powerset ×ˢ K : Finset (Finset ℕ × ℕ)) := by
        rintro ⟨S₁, k₁⟩ hp₁ ⟨S₂, k₂⟩ hp₂ hfeq
        rcases Finset.mem_product.mp hp₁ with ⟨hS₁, hk₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hS₂, hk₂⟩
        have hS₁_sub : S₁ ⊆ d.primeFactors := Finset.mem_powerset.mp hS₁
        have hS₂_sub : S₂ ⊆ d.primeFactors := Finset.mem_powerset.mp hS₂
        have hk₁D := (Finset.mem_filter.mp hk₁).1
        have hk₂D := (Finset.mem_filter.mp hk₂).1
        have hk₁d := (Finset.mem_filter.mp hk₁).2
        have hk₂d := (Finset.mem_filter.mp hk₂).2
        have hS₁_pr : ∀ q ∈ S₁, q.Prime := fun q hq => hP q (hd_sub (hS₁_sub hq))
        have hS₂_pr : ∀ q ∈ S₂, q.Prime := fun q hq => hP q (hd_sub (hS₂_sub hq))
        have hS₁_ne : (∏ q ∈ S₁, q) ≠ 0 := (Finset.prod_pos fun q hq => (hS₁_pr q hq).pos).ne'
        have hS₂_ne : (∏ q ∈ S₂, q) ≠ 0 := (Finset.prod_pos fun q hq => (hS₂_pr q hq).pos).ne'
        have hk₁_ne : k₁ ≠ 0 := ne_zero_of_mem_D_xi hP hk₁D
        have hk₂_ne : k₂ ≠ 0 := ne_zero_of_mem_D_xi hP hk₂D
        have hpf := congrArg Nat.primeFactors hfeq
        simp only [f] at hpf
        rw [Nat.primeFactors_mul hS₁_ne hk₁_ne, Nat.primeFactors_mul hS₂_ne hk₂_ne,
          Nat.primeFactors_prod hS₁_pr, Nat.primeFactors_prod hS₂_pr] at hpf
        have hinter := congrArg (· ∩ d.primeFactors) hpf
        have hd₁_disj : k₁.primeFactors ∩ d.primeFactors = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp hk₁d.disjoint_primeFactors
        have hd₂_disj : k₂.primeFactors ∩ d.primeFactors = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp hk₂d.disjoint_primeFactors
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁_sub,
          hd₁_disj, Finset.union_empty,
          Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₂_sub,
          hd₂_disj, Finset.union_empty] at hinter
        subst hinter
        have hk_eq : k₁ = k₂ := Nat.mul_left_cancel (Nat.pos_of_ne_zero hS₁_ne) hfeq
        exact Prod.ext rfl hk_eq
      calc ∑ p ∈ d.primeFactors.powerset ×ˢ K, selbergH g (f p)
          = ∑ m ∈ (d.primeFactors.powerset ×ˢ K).image f, selbergH g m := by
            rw [Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)]
        _ ≤ ∑ m ∈ D_xi P xi, selbergH g m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
              exact hf_maps p hp
            · intro m hm _
              exact selbergH_nonneg hg (primeFactors_subset_of_mem_D_xi hP hm)
        _ = selbergJ g P xi := rfl
    calc |selbergLam g P xi d|
        ≤ (1 / ((∏ p ∈ d.primeFactors, (1 - g p)) * selbergJ g P xi)) * ∑ k ∈ K, selbergH g k := hle1
      _ = ((1 / ∏ p ∈ d.primeFactors, (1 - g p)) * ∑ k ∈ K, selbergH g k) / selbergJ g P xi := by
          ring
      _ ≤ selbergJ g P xi / selbergJ g P xi := by gcongr
      _ = 1 := div_self hJ.ne'
  · unfold selbergLam
    simp only [hd, ↓reduceIte]
    norm_num

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Selberg Diagonalization Identity

Proves Selberg's diagonalization identity `selberg_quad_form_eq_inv_J`, showing that the
quadratic form evaluated at the optimal weights `selbergLam` equals `1 / selbergJ g P xi`.
-/

namespace BuchstabSwitching

/-! ### Selberg Diagonalization Identity -/

lemma inv_gProd_eq_sum_inv_selbergH {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {u : ℕ} (hu_sq : Squarefree u) (hu_sub : u.primeFactors ⊆ P) :
    1 / gProd g u = ∑ r ∈ u.divisors, 1 / selbergH g r := by
  have h1 : ∀ p ∈ u.primeFactors, 1 / g p = 1 + (1 - g p) / g p := by
    intro p hp
    have hgp : g p ≠ 0 := (hg p (hu_sub hp)).1.ne'
    field_simp [hgp]
    ring
  have hprod : 1 / gProd g u = ∏ p ∈ u.primeFactors, (1 + (1 - g p) / g p) := by
    unfold gProd
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simpa [one_div] using h1 p hp
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hS_sub : S ⊆ u.primeFactors := Finset.mem_powerset.mp hS
    refine Nat.mem_divisors.mpr ⟨?_, hu_sq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hu_sq]
    exact Finset.prod_dvd_prod_of_subset S u.primeFactors _ hS_sub
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁_pr : ∀ p ∈ S₁, p.Prime := fun p hp => hP p (hu_sub (Finset.mem_powerset.mp hS₁ hp))
    have hS₂_pr : ∀ p ∈ S₂, p.Prime := fun p hp => hP p (hu_sub (Finset.mem_powerset.mp hS₂ hp))
    have hpf := congrArg Nat.primeFactors heq
    rwa [Nat.primeFactors_prod hS₁_pr, Nat.primeFactors_prod hS₂_pr] at hpf
  · intro r hr
    rcases Nat.mem_divisors.mp hr with ⟨hru, _⟩
    have hr_sq : Squarefree r := hu_sq.squarefree_of_dvd hru
    have hr_sub : r.primeFactors ⊆ u.primeFactors := Nat.primeFactors_mono hru hu_sq.ne_zero
    exact ⟨r.primeFactors, Finset.mem_powerset.mpr hr_sub, Nat.prod_primeFactors_of_squarefree hr_sq⟩
  · intro S hS
    have hS_sub : S ⊆ P := (Finset.mem_powerset.mp hS).trans hu_sub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS_sub hp)
    unfold selbergH
    rw [Nat.primeFactors_prod hS_pr, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [inv_div]

lemma sum_moebius_divisors (q : ℕ) :
    ∑ m ∈ q.divisors, (ArithmeticFunction.moebius m : ℝ) = if q = 1 then 1 else 0 := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hzeta : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q =
        (1 : ArithmeticFunction ℤ) q := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply] at hzeta
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hzeta
    have hsum : ∑ x ∈ Nat.divisorsAntidiagonal q,
        ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
        ∑ m ∈ q.divisors, ArithmeticFunction.moebius m := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
        ArithmeticFunction.moebius x * (if y = 0 then (0 : ℤ) else 1))]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdiv_ne : q / m ≠ 0 := by
        rcases Nat.mem_divisors.mp hm with ⟨hm_dvd, _⟩
        intro h0
        have : q = m * (q / m) := (Nat.mul_div_cancel' hm_dvd).symm
        rw [h0, mul_zero] at this
        exact hq this
      simp [hdiv_ne]
    rw [hsum] at hzeta
    have h1 : (1 : ArithmeticFunction ℤ) q = if q = 1 then 1 else 0 := by
      simp [ArithmeticFunction.one_apply]
    rw [h1] at hzeta
    have hcast : ((∑ m ∈ q.divisors, ArithmeticFunction.moebius m : ℤ) : ℝ) =
        ((if q = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hzeta
    push_cast at hcast
    exact hcast

lemma selberg_diag_y {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1)
    {xi r : ℕ} (hr : r ∈ D_xi P xi) :
    ∑ d ∈ (D_xi P xi).filter (r ∣ ·), selbergLam g P xi d * gProd g d =
      (ArithmeticFunction.moebius r : ℝ) * selbergH g r / selbergJ g P xi := by
  set D := D_xi P xi
  set J := selbergJ g P xi
  have hr_pos := pos_of_mem_D_xi hP hr
  have hxi : 1 ≤ xi := hr_pos.trans_le ((mem_D_xi_iff P xi r).mp hr).2
  have hJ : 0 < J := lt_of_lt_of_le zero_lt_one (selbergJ_pos hP hg hxi)
  have hstep1 : ∀ d ∈ D.filter (r ∣ ·),
      selbergLam g P xi d * gProd g d =
        ∑ k ∈ (D_xi P (xi / d)).filter (Nat.Coprime · d),
          ((ArithmeticFunction.moebius d : ℝ) * selbergH g (d * k)) / J := by
    intro d hd
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hd_sub := primeFactors_subset_of_mem_D_xi hP hdD
    have hd_ne : d ≠ 0 := ne_zero_of_mem_D_xi hP hdD
    have hV_ne : (∏ p ∈ d.primeFactors, (1 - g p)) ≠ 0 :=
      (Finset.prod_pos fun p hp => sub_pos.mpr (hg p (hd_sub hp)).2).ne'
    have hhg : gProd g d / (∏ p ∈ d.primeFactors, (1 - g p)) = selbergH g d := by
      unfold gProd selbergH
      rw [← Finset.prod_div_distrib]
    have hdD' : d ∈ D_xi P xi := hdD
    unfold selbergLam
    simp only [hdD', ↓reduceIte]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkD : k ∈ D_xi P (xi / d) := (Finset.mem_filter.mp hk).1
    have hkd : Nat.Coprime k d := (Finset.mem_filter.mp hk).2
    have hk_ne : k ≠ 0 := ne_zero_of_mem_D_xi hP hkD
    rw [selbergH_mul_of_coprime g hkd.symm hd_ne hk_ne]
    calc ((ArithmeticFunction.moebius d : ℝ) / ((∏ p ∈ d.primeFactors, (1 - g p)) * J)) *
          selbergH g k * gProd g d
        = ((ArithmeticFunction.moebius d : ℝ) * (gProd g d / (∏ p ∈ d.primeFactors, (1 - g p))) *
            selbergH g k) / J := by ring
      _ = ((ArithmeticFunction.moebius d : ℝ) * (selbergH g d * selbergH g k)) / J := by
          rw [hhg]; ring
  rw [Finset.sum_congr rfl hstep1]
  let A : Finset (Σ d : ℕ, ℕ) :=
    (D.filter (r ∣ ·)).sigma (fun d => (D_xi P (xi / d)).filter (Nat.Coprime · d))
  let B : Finset (Σ n : ℕ, ℕ) :=
    (D.filter (r ∣ ·)).sigma (fun n => (n / r).divisors)
  have hsigma1 : ∑ d ∈ D.filter (r ∣ ·), ∑ k ∈ (D_xi P (xi / d)).filter (Nat.Coprime · d),
        ((ArithmeticFunction.moebius d : ℝ) * selbergH g (d * k)) / J =
      ∑ p ∈ A, ((ArithmeticFunction.moebius p.1 : ℝ) * selbergH g (p.1 * p.2)) / J := by
    rw [Finset.sum_sigma]
  have hsigma2 : ∑ p ∈ A, ((ArithmeticFunction.moebius p.1 : ℝ) * selbergH g (p.1 * p.2)) / J =
      ∑ q ∈ B, ((ArithmeticFunction.moebius (r * q.2) : ℝ) * selbergH g q.1) / J := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1 / r⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hp
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hp
      rcases hp with ⟨⟨hdD, hrd⟩, hkD, hkd⟩
      have hd_pos := pos_of_mem_D_xi hP hdD
      have hk_mem : k ∈ D := D_xi_mono_xi P (Nat.div_le_self xi d) hkD
      have hk_le : k ≤ xi / d := ((mem_D_xi_iff P (xi / d) k).mp hkD).2
      have hdk_le : d * k ≤ xi := (Nat.mul_le_mul_left d hk_le).trans (Nat.mul_div_le xi d)
      have hdk_mem : d * k ∈ D := mul_mem_D_xi hP hdD hk_mem hkd.symm hdk_le
      have hrdk : r ∣ d * k := hrd.trans (dvd_mul_right d k)
      have hm_eq : r * (d / r) = d := Nat.mul_div_cancel' hrd
      have hn_eq : d * k = r * ((d / r) * k) := by rw [← mul_assoc, hm_eq]
      have hdiv_eq : (d * k) / r = (d / r) * k := by
        rw [hn_eq, Nat.mul_div_right _ hr_pos]
      have hdk_ne : d * k ≠ 0 := ne_zero_of_mem_D_xi hP hdk_mem
      have hnr_ne : (d * k) / r ≠ 0 := by
        rcases hrd with ⟨m, rfl⟩
        have hm0 : m ≠ 0 := by rintro rfl; exact hd_pos.ne' (mul_zero r)
        rw [hdiv_eq]
        have : (r * m) / r = m := Nat.mul_div_right m hr_pos
        rw [this]
        exact mul_ne_zero hm0 (ne_zero_of_mem_D_xi hP hkD)
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdk_mem, hrdk⟩, ⟨⟨k, hdiv_eq⟩, hnr_ne⟩⟩
    · rintro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hrd₁ : r ∣ d₁ := hp₁.1.2
      have hrd₂ : r ∣ d₂ := hp₂.1.2
      have hd₁_pos := pos_of_mem_D_xi hP hp₁.1.1
      have hfst : d₁ * k₁ = d₂ * k₂ := congrArg Sigma.fst heq
      have hsnd : d₁ / r = d₂ / r := by
        have h := congrArg Sigma.snd heq
        simpa using h
      have hd_eq : d₁ = d₂ := by
        calc d₁ = r * (d₁ / r) := (Nat.mul_div_cancel' hrd₁).symm
          _ = r * (d₂ / r) := by rw [hsnd]
          _ = d₂ := Nat.mul_div_cancel' hrd₂
      subst hd_eq
      have hk_eq : k₁ = k₂ := Nat.mul_left_cancel hd₁_pos hfst
      simp [hk_eq]
    · rintro ⟨n, m⟩ hq
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨hnD, hrn⟩, ⟨hm_dvd, _⟩⟩
      let d := r * m
      let k := (n / r) / m
      have hdk : d * k = n := by
        calc (r * m) * ((n / r) / m) = r * (m * ((n / r) / m)) := mul_assoc _ _ _
          _ = r * (n / r) := by rw [Nat.mul_div_cancel' hm_dvd]
          _ = n := Nat.mul_div_cancel' hrn
      have hdD : d ∈ D := mem_D_xi_of_dvd hP hnD ⟨k, hdk.symm⟩
      have hd_pos := pos_of_mem_D_xi hP hdD
      have hkD_full : k ∈ D := mem_D_xi_of_dvd hP hnD ⟨d, by rw [mul_comm, hdk]⟩
      have hn_le : n ≤ xi := ((mem_D_xi_iff P xi n).mp hnD).2
      have hk_le : k ≤ xi / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hdk]; exact hn_le)
      have hkD : k ∈ D_xi P (xi / d) := by
        rcases (mem_D_xi_iff P xi k).mp hkD_full with ⟨hS, _⟩
        exact (mem_D_xi_iff P (xi / d) k).mpr ⟨hS, hk_le⟩
      have hn_sq := squarefree_of_mem_D_xi hP hnD
      have hdk_sq : Squarefree (d * k) := by rw [hdk]; exact hn_sq
      have hkd : Nat.Coprime k d := (Nat.coprime_of_squarefree_mul hdk_sq).symm
      refine ⟨⟨d, k⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_sigma, Finset.mem_filter]
        exact ⟨⟨hdD, dvd_mul_right r m⟩, ⟨hkD, hkd⟩⟩
      · have hd_div : d / r = m := Nat.mul_div_right m hr_pos
        simp [hdk, hd_div]
    · rintro ⟨d, k⟩ hp
      simp only [A, Finset.mem_sigma, Finset.mem_filter] at hp
      have hrd : r ∣ d := hp.1.2
      rw [Nat.mul_div_cancel' hrd]
  rw [hsigma1, hsigma2]
  have hsigma3 : ∑ q ∈ B, ((ArithmeticFunction.moebius (r * q.2) : ℝ) * selbergH g q.1) / J =
      ∑ n ∈ D.filter (r ∣ ·),
        ((ArithmeticFunction.moebius r : ℝ) * selbergH g n / J) *
          ∑ m ∈ (n / r).divisors, (ArithmeticFunction.moebius m : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnD : n ∈ D := (Finset.mem_filter.mp hn).1
    have hrn : r ∣ n := (Finset.mem_filter.mp hn).2
    have hn_sq := squarefree_of_mem_D_xi hP hnD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_dvd : m ∣ n / r := (Nat.mem_divisors.mp hm).1
    have hrm_dvd : r * m ∣ n := by
      rcases hm_dvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc n = r * (n / r) := (Nat.mul_div_cancel' hrn).symm
        _ = r * (m * k) := by rw [hk]
        _ = r * m * k := (mul_assoc _ _ _).symm
    have hrm_sq : Squarefree (r * m) := hn_sq.squarefree_of_dvd hrm_dvd
    have hrm_cop : Nat.Coprime r m := Nat.coprime_of_squarefree_mul hrm_sq
    have hmu_mul : ArithmeticFunction.moebius (r * m) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius m :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hrm_cop
    rw [hmu_mul]
    push_cast
    ring
  rw [hsigma3]
  have hcollapse : ∀ n ∈ D.filter (r ∣ ·),
      ((ArithmeticFunction.moebius r : ℝ) * selbergH g n / J) *
        ∑ m ∈ (n / r).divisors, (ArithmeticFunction.moebius m : ℝ) =
      if n = r then (ArithmeticFunction.moebius r : ℝ) * selbergH g r / J else 0 := by
    intro n hn
    have hrn : r ∣ n := (Finset.mem_filter.mp hn).2
    rw [sum_moebius_divisors]
    have hdiv1 : n / r = 1 ↔ n = r := by
      constructor
      · intro h
        calc n = r * (n / r) := (Nat.mul_div_cancel' hrn).symm
          _ = r * 1 := by rw [h]
          _ = r := mul_one r
      · rintro rfl
        exact Nat.div_self hr_pos
    by_cases hnr : n = r
    · simp [hnr, Nat.div_self hr_pos]
    · have hnr' : n / r ≠ 1 := fun h => hnr (hdiv1.mp h)
      simp [hnr, hnr']
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  have hrmem : r ∈ D.filter (r ∣ ·) := Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
  simp [hrmem]

/-- Selberg's diagonalization identity: the quadratic form at optimal weights equals `1 / J(P, ξ)`. -/
theorem selberg_quad_form_eq_inv_J {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {xi : ℕ} (hxi : 1 ≤ xi) :
    ∑ d₁ ∈ D_xi P xi, ∑ d₂ ∈ D_xi P xi,
        selbergLam g P xi d₁ * selbergLam g P xi d₂ * gProd g (Nat.lcm d₁ d₂) =
      1 / selbergJ g P xi := by
  set D := D_xi P xi
  set lam := selbergLam g P xi
  set J := selbergJ g P xi
  have hJ : 0 < J := lt_of_lt_of_le zero_lt_one (selbergJ_pos hP hg hxi)
  have hexp : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then
          (1 / selbergH g r) * (lam d₁ * gProd g d₁) * (lam d₂ * gProd g d₂)
        else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_pos := pos_of_mem_D_xi hP hd₁
    have hd₂_pos := pos_of_mem_D_xi hP hd₂
    have hd₁_sq := squarefree_of_mem_D_xi hP hd₁
    have hd₁_sub := primeFactors_subset_of_mem_D_xi hP hd₁
    set u := Nat.gcd d₁ d₂
    have hu_dvd₁ : u ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
    have hu_sq : Squarefree u := hd₁_sq.squarefree_of_dvd hu_dvd₁
    have hu_sub : u.primeFactors ⊆ P :=
      (Nat.primeFactors_mono hu_dvd₁ hd₁_pos.ne').trans hd₁_sub
    have hu_pos : 0 < gProd g u := gProd_pos hg hu_sub
    have hlcm_eq : gProd g (Nat.lcm d₁ d₂) =
        gProd g d₁ * gProd g d₂ * (1 / gProd g u) := by
      have h := gProd_lcm_mul_gcd g hd₁_pos.ne' hd₂_pos.ne'
      field_simp [hu_pos.ne']
      linarith
    rw [hlcm_eq, inv_gProd_eq_sum_inv_selbergH hP hg hu_sq hu_sub]
    have hdiv_sub : u.divisors ⊆ D := by
      intro r hr
      exact mem_D_xi_of_dvd hP hd₁ ((Nat.mem_divisors.mp hr).1.trans hu_dvd₁)
    have hsum_u : ∑ r ∈ u.divisors, (1 / selbergH g r) =
        ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then 1 / selbergH g r else 0 := by
      rw [← Finset.sum_subset hdiv_sub]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hru : r ∣ u := (Nat.mem_divisors.mp hr).1
        have hrd : r ∣ d₁ ∧ r ∣ d₂ := Nat.dvd_gcd_iff.mp hru
        simp [hrd]
      · intro r _ hrn
        have hru : ¬ r ∣ u := fun h => hrn (Nat.mem_divisors.mpr ⟨h, hu_sq.ne_zero⟩)
        have hrd : ¬ (r ∣ d₁ ∧ r ∣ d₂) := fun h => hru (Nat.dvd_gcd h.1 h.2)
        simp [hrd]
    rw [hsum_u, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrd : r ∣ d₁ ∧ r ∣ d₂
    · simp [hrd]; ring
    · simp [hrd]
  have hswap : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂) =
      ∑ r ∈ D, (1 / selbergH g r) *
        (∑ d₁ ∈ D.filter (r ∣ ·), lam d₁ * gProd g d₁) *
        (∑ d₂ ∈ D.filter (r ∣ ·), lam d₂ * gProd g d₂) := by
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * gProd g (Nat.lcm d₁ d₂)
        = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (1 / selbergH g r) * (lam d₁ * gProd g d₁) * (lam d₂ * gProd g d₂)
            else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          exact hexp d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (1 / selbergH g r) * (lam d₁ * gProd g d₁) * (lam d₂ * gProd g d₂)
            else 0 := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (1 / selbergH g r) * (lam d₁ * gProd g d₁) * (lam d₂ * gProd g d₂)
            else 0 := Finset.sum_comm
      _ = ∑ r ∈ D, (1 / selbergH g r) *
            (∑ d₁ ∈ D.filter (r ∣ ·), lam d₁ * gProd g d₁) *
            (∑ d₂ ∈ D.filter (r ∣ ·), lam d₂ * gProd g d₂) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_assoc]
          simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases hr₁ : r ∣ d₁ <;> by_cases hr₂ : r ∣ d₂ <;>
            simp [hr₁, hr₂, mul_assoc, mul_comm, mul_left_comm]
  rw [hswap]
  have hdiag : ∀ r ∈ D,
      (1 / selbergH g r) *
        (∑ d₁ ∈ D.filter (r ∣ ·), lam d₁ * gProd g d₁) *
        (∑ d₂ ∈ D.filter (r ∣ ·), lam d₂ * gProd g d₂) =
      selbergH g r / J ^ 2 := by
    intro r hr
    rw [selberg_diag_y hP hg hr]
    have hr_sq := squarefree_of_mem_D_xi hP hr
    have hr_sub := primeFactors_subset_of_mem_D_xi hP hr
    have hH_pos := selbergH_pos hg hr_sub
    have hmu_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      have hm := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_sq
      exact_mod_cast hm
    calc (1 / selbergH g r) *
          ((ArithmeticFunction.moebius r : ℝ) * selbergH g r / J) *
          ((ArithmeticFunction.moebius r : ℝ) * selbergH g r / J)
        = (ArithmeticFunction.moebius r : ℝ) ^ 2 * (selbergH g r / selbergH g r) *
            (selbergH g r / J ^ 2) := by ring
      _ = 1 * 1 * (selbergH g r / J ^ 2) := by rw [hmu_sq, div_self hH_pos.ne']
      _ = selbergH g r / J ^ 2 := by ring
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_div]
  change J / J ^ 2 = 1 / J
  field_simp [hJ.ne']

end BuchstabSwitching
end SphMS
