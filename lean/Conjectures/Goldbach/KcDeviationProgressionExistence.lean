import Mathlib
import Main
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.GrhWindowsWindow
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.CombL2
import Conjectures.Goldbach.KcDeviationProgressionExistence.B

/-!
Skeleton for KcDeviationProgressionExistence (K-C Prop 3AB(iii)); GRH is a theorem here
(LFunction_eq_zero_re from Main, which is SingleN2sSelberg.GRHProp).

Route (two-scale circle method, d = 1 with a polylog rate, then a trivial reduction to progressions).
M = floor N, H = floor (N ^ theta), X = 3 (M + 1), Q = Qpar Bv H = (Nat.log 2 (H + 2)) ^ Bv polylog.
SH = short prime sum of length H, P = tent-weighted von Mangoldt sum of length X (library).
The n-th Fourier coefficient of SH * P (resp. conj SH * P) is rhoM n (resp. rhoP n), a tent-weighted
version of Rm n (resp. Rp n) up to prime powers. The model Fmod lives on the major arcs of level Q
around a/q with radius Q/(qH) and equals (mu q / phi q)^2 TH(+-beta) vSum(beta) there; its n-th
coefficient is sQ Q n * J n up to 2 Q H^2 / X, with sQ the truncated singular series and J >= H/3.
Bessel: sum over n of |rho n - coeff Fmod n|^2 <= int |G - Fmod|^2, which is small by
Vinogradov (minor arcs, short sum), GRH for the short sum on major arcs (Abel summation from
GrhWindowsWindow) and the comb L2 bound (CombL2) for P on major arcs.
-/

open scoped BigOperators

namespace KcPE

-- @@ final

theorem final_log16 : 1 < Real.log (16:ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- Reduction of the statement to CoreProp: progressions cost at most (log N)^A, small N trivial. -/
theorem final_reduction (hcore : CoreProp) : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ A : ℝ, 1 ≤ A → ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, 16 ≤ N → let h := N ^ θ; ∀ (d : ℕ) (a : ℤ), 1 ≤ d → (d : ℝ) ≤ (Real.log N) ^ A → (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * (N / (d : ℝ)) / Real.log (Real.log N)) := by
  intro w twin C2' S A hA θ hθ1 hθ2
  have hθ0 : 0 < θ := by linarith
  obtain ⟨C0, hC0, M0, hM⟩ := hcore θ hθ0 hθ2 (A + 1) (by linarith)
  have hK16 : (16:ℝ) ≤ (M0:ℝ) + 16 := by have : (0:ℝ) ≤ M0 := Nat.cast_nonneg _; linarith
  have hL1 : 1 < Real.log ((M0:ℝ) + 16) :=
    lt_of_lt_of_le final_log16 (Real.log_le_log (by norm_num) hK16)
  have hLL : 0 < Real.log (Real.log ((M0:ℝ) + 16)) := Real.log_pos hL1
  have hLA : 0 < Real.log ((M0:ℝ) + 16) ^ A := Real.rpow_pos_of_pos (by linarith) A
  set K : ℝ := (M0:ℝ) + 16 with hKdef
  set L : ℝ := Real.log K with hLdef
  have hC2b : 0 < 2 * K * L ^ A * Real.log L / 16 := by
    have : 0 < K := by linarith
    positivity
  refine ⟨1/240, max (C0 * 2 ^ (A + 1)) (2 * K * L ^ A * Real.log L / 16), by norm_num,
    lt_max_of_lt_right hC2b, ?_⟩
  intro N hN h d a hd1 hdA
  have hN0 : 0 < N := by linarith
  have hlogN : 1 < Real.log N := lt_of_lt_of_le final_log16 (Real.log_le_log (by norm_num) hN)
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlogN
  have hllle : Real.log (Real.log N) ≤ Real.log N := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log N by linarith); linarith
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  have hRHS : 0 < (N / (d:ℝ)) / Real.log (Real.log N) := by positivity
  have hMle : ((⌊N⌋₊ : ℕ) : ℝ) ≤ N := Nat.floor_le hN0.le
  have hMlt : N < ((⌊N⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one N
  by_cases hMM : M0 ≤ ⌊N⌋₊
  · have hM15 : (15:ℝ) < ((⌊N⌋₊ : ℕ) : ℝ) := by linarith
    have hh1 : 1 ≤ h := Real.one_le_rpow (by linarith) hθ0.le
    have hHle : ((⌊h⌋₊ : ℕ) : ℝ) ≤ h := Nat.floor_le (by linarith)
    have hHlt : h < ((⌊h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one h
    have hH1 : (1:ℝ) ≤ ((⌊h⌋₊ : ℕ) : ℝ) := by
      have : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by exact_mod_cast hh1)
      exact_mod_cast this
    have hh2 : h ≤ 2 * ((⌊h⌋₊ : ℕ) : ℝ) := by linarith
    have hMpow : ((⌊N⌋₊ : ℕ) : ℝ) ^ θ ≤ h :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hMle hθ0.le
    have cond1 : ((⌊N⌋₊ : ℕ) : ℝ) ^ θ ≤ 2 * ((⌊h⌋₊ : ℕ) : ℝ) := by linarith
    have cond2 : ((⌊h⌋₊ : ℕ) : ℝ) ≤ 2 * ((⌊N⌋₊ : ℕ) : ℝ) ^ θ := by
      have h1 : h ≤ (2 * ((⌊N⌋₊ : ℕ) : ℝ)) ^ θ :=
        Real.rpow_le_rpow hN0.le (by linarith) hθ0.le
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
      have h2 : (2:ℝ) ^ θ ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hθ2.le
        simpa using this
      have h3 : 0 ≤ ((⌊N⌋₊ : ℕ) : ℝ) ^ θ := by positivity
      nlinarith
    have hcnt := hM ⌊N⌋₊ ⌊h⌋₊ hMM cond1 cond2
    have hsub : ((Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧
        ¬ ((∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n - t)) ≥ 1/240 * h * S n ∧
          (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n + t)) ≥ 1/240 * h * S n))).card ≤
        ((Finset.Icc (⌊N⌋₊ + 1) (2 * ⌊N⌋₊ + 2)).filter (fun n => Even n ∧
          (Rm ⌊h⌋₊ n < (1/120) * (⌊h⌋₊ : ℝ) * sing n ∨
            Rp ⌊h⌋₊ n < (1/120) * (⌊h⌋₊ : ℝ) * sing n))).card := by
      apply Finset.card_le_card
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hn2⟩, hev, -, hnot⟩ := hn
      refine ⟨⟨hn1, ?_⟩, hev, ?_⟩
      · have hf := Nat.floor_le (show (0:ℝ) ≤ 2 * N by linarith)
        have hn2' : (n:ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast hn2
        have : (n:ℝ) < 2 * ((⌊N⌋₊ : ℕ) : ℝ) + 2 := by linarith
        have : n < 2 * ⌊N⌋₊ + 2 := by exact_mod_cast this
        omega
      · by_contra hc
        push Not at hc
        obtain ⟨hc1, hc2⟩ := hc
        apply hnot
        have hs : (1:ℝ) ≤ sing n := sing_ge_one n
        have hSn : S n = sing n := rfl
        have hcmp : 1/240 * h * S n ≤ (1/120) * (⌊h⌋₊ : ℝ) * sing n := by
          rw [hSn]; nlinarith
        have e1 : (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n - t)) = Rm ⌊h⌋₊ n := rfl
        have e2 : (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n + t)) = Rp ⌊h⌋₊ n := rfl
        rw [e1, e2]
        exact ⟨le_trans hcmp hc1, le_trans hcmp hc2⟩
    have hsubR := (Nat.cast_le (α := ℝ)).mpr hsub
    refine le_trans hsubR (le_trans hcnt ?_)
    -- analytic comparison
    have hMpos : (0:ℝ) < ((⌊N⌋₊ : ℕ) : ℝ) := by linarith
    have hNM2 : N ≤ ((⌊N⌋₊ : ℕ) : ℝ) * ((⌊N⌋₊ : ℕ) : ℝ) := by nlinarith
    have hlogM : Real.log N / 2 ≤ Real.log ((⌊N⌋₊ : ℕ) : ℝ) := by
      have := Real.log_le_log hN0 hNM2
      rw [Real.log_mul hMpos.ne' hMpos.ne'] at this
      linarith
    have hpow : (Real.log N / 2) ^ (A + 1) ≤ (Real.log ((⌊N⌋₊ : ℕ) : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow (by linarith) hlogM (by linarith)
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_add_one (by linarith)] at hpow
    have hLApos : 0 < Real.log N ^ A := Real.rpow_pos_of_pos (by linarith) A
    have h2A : 0 < (2:ℝ) ^ (A + 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hden : 0 < Real.log N ^ A * Real.log N / 2 ^ (A + 1) := by positivity
    have step1 : C0 * ((⌊N⌋₊ : ℕ) : ℝ) / Real.log ((⌊N⌋₊ : ℕ) : ℝ) ^ (A + 1) ≤
        C0 * N / (Real.log N ^ A * Real.log N / 2 ^ (A + 1)) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMle hC0.le) hden hpow
    have step2 : C0 * N / (Real.log N ^ A * Real.log N / 2 ^ (A + 1)) ≤
        (C0 * 2 ^ (A + 1)) * (N / (d:ℝ)) / Real.log (Real.log N) := by
      have e : C0 * N / (Real.log N ^ A * Real.log N / 2 ^ (A + 1)) =
          (C0 * 2 ^ (A + 1) * N) / (Real.log N ^ A * Real.log N) := by
        rw [div_div_eq_mul_div]; ring
      have e2 : (C0 * 2 ^ (A + 1)) * (N / (d:ℝ)) / Real.log (Real.log N) =
          (C0 * 2 ^ (A + 1) * N) / ((d:ℝ) * Real.log (Real.log N)) := by
        rw [mul_div_assoc', div_div]
      rw [e, e2]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul hdA hllle hll.le hLApos.le
    have step3 : (C0 * 2 ^ (A + 1)) * (N / (d:ℝ)) / Real.log (Real.log N) ≤
        max (C0 * 2 ^ (A + 1)) (2 * K * L ^ A * Real.log L / 16) *
          (N / (d:ℝ)) / Real.log (Real.log N) := by
      apply div_le_div_of_nonneg_right _ hll.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact le_trans (le_trans step1 step2) step3
  · push Not at hMM
    have hNK : N ≤ K := by
      have : ((⌊N⌋₊ : ℕ) : ℝ) + 1 ≤ (M0 : ℝ) := by exact_mod_cast hMM
      linarith
    have hcard : ((Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧
        ¬ ((∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n - t)) ≥ 1/240 * h * S n ∧
          (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n + t)) ≥ 1/240 * h * S n))).card ≤ ⌊2 * N⌋₊ := by
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Nat.card_Icc]; omega
    have hcardR : (((Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧
        ¬ ((∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n - t)) ≥ 1/240 * h * S n ∧
          (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n + t)) ≥ 1/240 * h * S n))).card : ℝ) ≤ 2 * K := by
      have h1 : (((Finset.Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧
        ¬ ((∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n - t)) ≥ 1/240 * h * S n ∧
          (∑ t ∈ Finset.Icc 1 ⌊h⌋₊, w t * w (n + t)) ≥ 1/240 * h * S n))).card : ℝ) ≤
          ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 := Nat.floor_le (show (0:ℝ) ≤ 2 * N by linarith)
      linarith
    refine le_trans hcardR ?_
    have hlogle : Real.log N ≤ L := Real.log_le_log hN0 hNK
    have hdL : (d:ℝ) ≤ L ^ A := le_trans hdA (Real.rpow_le_rpow (by linarith) hlogle (by linarith))
    have hllL : Real.log (Real.log N) ≤ Real.log L := Real.log_le_log (by linarith) hlogle
    have hlow : 16 / (L ^ A * Real.log L) ≤ (N / (d:ℝ)) / Real.log (Real.log N) := by
      rw [div_div]
      apply div_le_div₀ (by linarith) hN (by positivity)
      exact mul_le_mul hdL hllL hll.le hLA.le
    calc 2 * K = (2 * K * L ^ A * Real.log L / 16) * (16 / (L ^ A * Real.log L)) := by
          field_simp
      _ ≤ max (C0 * 2 ^ (A + 1)) (2 * K * L ^ A * Real.log L / 16) *
            ((N / (d:ℝ)) / Real.log (Real.log N)) :=
          mul_le_mul (le_max_right _ _) hlow (by positivity) (le_trans hC2b.le (le_max_right _ _))
      _ = max (C0 * 2 ^ (A + 1)) (2 * K * L ^ A * Real.log L / 16) *
            (N / (d:ℝ)) / Real.log (Real.log N) := (mul_div_assoc _ _ _).symm

end KcPE

theorem Conjectures.Goldbach.KcDeviationProgressionExistence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ A : ℝ, 1 ≤ A → ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, 16 ≤ N → let h := N ^ θ; ∀ (d : ℕ) (a : ℤ), 1 ≤ d → (d : ℝ) ≤ (Real.log N) ^ A → (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * (N / (d : ℝ)) / Real.log (Real.log N)) :=
  KcPE.final_reduction KcPE.core_count
