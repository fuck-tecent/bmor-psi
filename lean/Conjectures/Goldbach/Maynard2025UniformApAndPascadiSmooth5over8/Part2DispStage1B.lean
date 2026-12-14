import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage1A

/-!
`Part2DispStage1B`: Stage-1 dispersion setup and `S₃ - M₀`, `S₂ - M₀` bounds for Part 2:
1. Elementary divisor & totient rpow bounds (`divisor_card_le_rpow`, `div_totient_le_divisor_card`,
   `inv_totient_le_rpow`, `sum_inv_totient_le_rpow`) and Möbius coprimality indicator.
2. Exact Stage-1 Cauchy–Schwarz inequality (`stage1_cs_le`):
   `(bilApDisc Qset Kset Mset α β a)^2 ≤ Qset.card * Mset.card * (S₁ - 2 S₂ + S₃)`.
3. `stage1_S3_sub_M0_bound`: `|S₃ - M₀| ≤ C * Kset.card^2 * Q^(δ - 1)` via `poisson_coprime_sum_bound`.
4. `stage1_S2_sub_M0_bound`: `|S₂ - M₀|` via 1D Poisson in `m mod q`, exact `h = 0` cancellation with
   `M₀`, Möbius + `q / φ(q)` expansion, reciprocity (`crossCuspExp_reciprocity`), and the uniform 1D
   incomplete Kloosterman Weil bound (`s2_osc_1d_weil_bound`).
-/

namespace MaynardPascadi.Part2Stage1B

open Finset Filter MeasureTheory Set Real
open scoped FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A

noncomputable section

/-! ### 1. Elementary divisor, totient, Möbius, and `𝓕 dispPhiS 0` lemmas -/

/-- For every `δ > 0`, `τ(n) ≤ C_δ * n^δ` for all `n ≥ 1`, from `r3Tau_bound` and `r3Tau_rpow`. -/
theorem divisor_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let p : ℕ := ⌈1 / δ⌉₊ + 1
  have hp_pos : 0 < p := by dsimp only [p]; omega
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have h1p_le : 1 / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ hp_rpos]
    have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / δ⌉₊ : ℝ) < (p : ℝ) := by dsimp only [p]; push_cast; linarith
    have h3 : 1 / δ ≤ (p : ℝ) := h1.trans h2.le
    have h4 := (div_le_iff₀ hδ).mp h3
    linarith
  refine ⟨(p : ℝ) ^ (2 ^ p : ℕ), by positivity, fun n hn => ?_⟩
  have h1 : (n.divisors.card : ℝ) ≤ (r3Tau n : ℝ) := by
    exact_mod_cast r3Tau_bound (by omega : 0 < n) le_rfl
  have h2 : (r3Tau n : ℝ) ≤ (p : ℝ) ^ (2 ^ p : ℕ) * (n : ℝ) ^ (1 / (p : ℝ)) :=
    r3Tau_rpow n p hp_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3 : (n : ℝ) ^ (1 / (p : ℝ)) ≤ (n : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hn1 h1p_le
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- `q / φ(q) ≤ τ(q)` for all `q ≥ 1`. -/
theorem div_totient_le_divisor_card {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ (q.divisors.card : ℝ) := by
  rw [totient_ratio_eq_sum_sqf hq]
  have h1 : (∑ e ∈ q.divisors.filter Squarefree, 1 / (Nat.totient e : ℝ)) ≤
      ∑ _e ∈ q.divisors.filter Squarefree, (1 : ℝ) := by
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
    have hφ1 : (1 : ℝ) ≤ (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
    exact div_le_one_of_le₀ hφ1 (by positivity)
  calc _ ≤ ((q.divisors.filter Squarefree).card : ℝ) := by simpa using h1
    _ ≤ (q.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- `1 / φ(q) ≤ C_δ * q^(δ - 1)` for all `q ≥ 1`. -/
theorem inv_totient_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → 1 / (Nat.totient q : ℝ) ≤ C * (q : ℝ) ^ (δ - 1) := by
  obtain ⟨C, hC, hτ⟩ := divisor_card_le_rpow hδ
  refine ⟨C, hC, fun q hq => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : 1 / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) := by
    field_simp [hqpos.ne']
  rw [h1]
  calc ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
      ≤ (q.divisors.card : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right (div_totient_le_divisor_card hq) hqpos.le
    _ ≤ (C * (q : ℝ) ^ δ) / (q : ℝ) := div_le_div_of_nonneg_right (hτ q hq) hqpos.le
    _ = C * ((q : ℝ) ^ δ / (q : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C * (q : ℝ) ^ (δ - 1) := by rw [← Real.rpow_sub hqpos]

/-- Harmonic sum bound `∑_{n=1}^N 1/n ≤ 1 + log N` for all `N ≥ 1`. -/
theorem harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      have hih := ih hm
      linarith

/-- Elementary log-to-rpow bound: `1 + log x ≤ (1 + 1 / η) * x^η` for all `η > 0`, `x ≥ 1`. -/
theorem one_add_log_le_rpow {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / η) * x ^ η := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hlog : Real.log x ≤ (1 / η) * x ^ η := by
    have he := Real.add_one_le_exp (η * Real.log x)
    have hrpow : Real.exp (η * Real.log x) = x ^ η := by
      rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hrpow] at he
    have h2 : η * Real.log x ≤ x ^ η := by linarith
    have h3 : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
    linarith [show x ^ η / η = (1 / η) * x ^ η by ring]
  calc 1 + Real.log x ≤ 1 * x ^ η + (1 / η) * x ^ η := add_le_add (by linarith) hlog
    _ = (1 + 1 / η) * x ^ η := by ring

/-- `∑_{e=1}^N 1 / φ(e) ≤ C_δ * N^δ` for all `N ≥ 1`. -/
theorem sum_inv_totient_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ e ∈ Finset.Icc 1 N, 1 / (Nat.totient e : ℝ) ≤ C * (N : ℝ) ^ δ := by
  obtain ⟨C1, hC1, hτ⟩ := divisor_card_le_rpow (half_pos hδ)
  refine ⟨C1 * (1 + 1 / (δ / 2)), by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hterm : ∀ e ∈ Finset.Icc 1 N,
      1 / (Nat.totient e : ℝ) ≤ (C1 * (N : ℝ) ^ (δ / 2)) * (1 / (e : ℝ)) := fun e he => by
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have heN : e ≤ N := (Finset.mem_Icc.mp he).2
    have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have h1 : 1 / (Nat.totient e : ℝ) = ((e : ℝ) / (Nat.totient e : ℝ)) * (1 / (e : ℝ)) := by
      field_simp [hepos.ne']
    rw [h1]
    have h2 : (e : ℝ) / (Nat.totient e : ℝ) ≤ C1 * (e : ℝ) ^ (δ / 2) :=
      (div_totient_le_divisor_card he1).trans (hτ e he1)
    have h3 : (e : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow hepos.le (by exact_mod_cast heN) (by positivity)
    exact mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hC1.le)) (by positivity)
  calc ∑ e ∈ Finset.Icc 1 N, 1 / (Nat.totient e : ℝ)
      ≤ ∑ e ∈ Finset.Icc 1 N, (C1 * (N : ℝ) ^ (δ / 2)) * (1 / (e : ℝ)) := Finset.sum_le_sum hterm
    _ = (C1 * (N : ℝ) ^ (δ / 2)) * ∑ e ∈ Finset.Icc 1 N, 1 / (e : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (C1 * (N : ℝ) ^ (δ / 2)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hN) (by positivity)
    _ ≤ (C1 * (N : ℝ) ^ (δ / 2)) * ((1 + 1 / (δ / 2)) * (N : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left (one_add_log_le_rpow (half_pos hδ) hN1) (by positivity)
    _ = (C1 * (1 + 1 / (δ / 2))) * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2)) := by ring
    _ = (C1 * (1 + 1 / (δ / 2))) * (N : ℝ) ^ δ := by
        rw [← Real.rpow_add hNpos, add_halves]

/-- Exact Möbius divisor sum identity `∑_{d ∣ n} μ(d) = 1_{n = 1}` for `n ≥ 1`. -/
theorem sum_moebius_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.moebius d *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) e))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hq0 : n / d ≠ 0 := by
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    exact (Nat.div_pos hd_le hd_pos).ne'
  simp [ArithmeticFunction.zeta_apply, hq0]

/-- Möbius coprimality expansion:
`1_{q.Coprime n} = ∑_{d ∈ n.divisors, d ∣ q} μ(d)` in `ℂ` for `1 ≤ q, 1 ≤ n`. -/
theorem sum_moebius_coprime_indicator {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (if q.Coprime n then (1 : ℂ) else 0) =
      ∑ d ∈ n.divisors, if d ∣ q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have hg1 : 1 ≤ q.gcd n := Nat.gcd_pos_of_pos_left n (by omega)
  have hmob : (∑ d ∈ (q.gcd n).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if q.gcd n = 1 then (1 : ℂ) else 0 := by
    have hZ := sum_moebius_divisors_eq hg1
    have hC := congr_arg (fun z : ℤ => (z : ℂ)) hZ
    push_cast at hC
    simpa [apply_ite (Int.cast (R := ℂ))] using hC
  have h1 : (if q.Coprime n then (1 : ℂ) else 0) = if q.gcd n = 1 then (1 : ℂ) else 0 := by
    by_cases hc : q.Coprime n
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
  rw [h1, ← hmob, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter]
  constructor
  · rintro ⟨hdg, _⟩
    exact ⟨⟨hdg.trans (Nat.gcd_dvd_right q n), by omega⟩, hdg.trans (Nat.gcd_dvd_left q n)⟩
  · rintro ⟨⟨hdn, _⟩, hdq⟩
    exact ⟨Nat.dvd_gcd hdq hdn, by omega⟩

/-- Norm bound `‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1`. -/
theorem norm_moebius_le_one (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

/-- `𝓕 dispPhiS 0` equals the nonnegative real integral `∫ t, dispPhi t`. -/
theorem fourier_dispPhiS_zero_eq_real :
    𝓕 (dispPhiS : ℝ → ℂ) 0 = (((∫ t : ℝ, dispPhi t) : ℝ) : ℂ) ∧
    0 ≤ ∫ t : ℝ, dispPhi t := by
  have h1 : 𝓕 (dispPhiS : ℝ → ℂ) 0 = ∫ t : ℝ, ((dispPhi t : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp [dispPhiS_apply]
  have h2 : (∫ t : ℝ, ((dispPhi t : ℝ) : ℂ)) = (((∫ t : ℝ, dispPhi t) : ℝ) : ℂ) := by
    have hcomp : HasCompactSupport dispPhi :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
        by_contra hnot; exact hx (dispPhi_eq_zero_of_not_mem hnot)
    have hint : Integrable dispPhi := dispPhi_contDiff.continuous.integrable_of_hasCompactSupport hcomp
    simpa using Complex.ofRealCLM.integral_comp_comm hint
  exact ⟨h1.trans h2, MeasureTheory.integral_nonneg dispPhi_nonneg⟩

/-- Safe modular inverse exponential phase `e(t * k⁻¹ / q)` (equal to `0` if `q = 0` or `¬ k.Coprime q`),
eliminating `[NeZero q]` plumbing inside sums over `q : ℕ`. -/
def invPhase (q k : ℕ) (t : ℤ) : ℂ :=
  if hq : q ≠ 0 then
    let : NeZero q := ⟨hq⟩
    if hk : k.Coprime q then ZMod.stdAddChar ((t : ZMod q) * (↑(ZMod.unitOfCoprime k hk)⁻¹ : ZMod q)) else 0
  else 0

theorem invPhase_eq_stdAddChar {q k : ℕ} [NeZero q] (hk : k.Coprime q) (t : ℤ) :
    invPhase q k t = ZMod.stdAddChar ((t : ZMod q) * (↑(ZMod.unitOfCoprime k hk)⁻¹ : ZMod q)) := by
  unfold invPhase
  rw [dite_eq_left (NeZero.ne q), dite_eq_left hk]

theorem invPhase_norm_le_one (q k : ℕ) (t : ℤ) : ‖invPhase q k t‖ ≤ 1 := by
  unfold invPhase
  by_cases hq : q ≠ 0
  · rw [dite_eq_left hq]
    let : NeZero q := ⟨hq⟩
    by_cases hk : k.Coprime q
    · rw [dite_eq_left hk]
      set z : ZMod q := (t : ZMod q) * (↑(ZMod.unitOfCoprime k hk)⁻¹ : ZMod q)
      have hz : z = ((z.val : ℤ) : ZMod q) := by simp
      rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    · rw [dite_eq_right hk, norm_zero]; exact zero_le_one
  · rw [dite_eq_right hq, norm_zero]; exact zero_le_one

theorem invPhase_zero_right {q k : ℕ} (hq : q ≠ 0) (hk : k.Coprime q) :
    invPhase q k 0 = 1 := by
  let : NeZero q := ⟨hq⟩
  rw [invPhase_eq_stdAddChar hk 0]
  simp [AddChar.map_zero_eq_one]

/-! ### 2. Stage-1 bilinear AP discrepancy and dispersion Cauchy–Schwarz (`S₁ - 2 S₂ + S₃`) -/

/-- The `L¹` AP discrepancy of the bilinear convolution `(α * β)` over moduli `q ∈ Qset`. -/
def bilApDisc (Qset Kset Mset : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ Qset,
    |(∑ k ∈ Kset, ∑ m ∈ Mset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then α k * β m else 0) -
      (1 / (Nat.totient q : ℝ)) *
        (∑ k ∈ Kset, ∑ m ∈ Mset, if Nat.Coprime (k * m) q then α k * β m else 0)|

/-- Stage-1 dispersion `S₁` (smoothly weighted in `q` and `m`). -/
def stage1S1 (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    dispPhi ((q : ℝ) / Q) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, α k₁ * α k₂ *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
            ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M)

/-- Stage-1 dispersion `S₂`. -/
def stage1S2 (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) *
      (∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂) *
      ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), α k₁ *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M)

/-- Stage-1 dispersion `S₃`. -/
def stage1S3 (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2) *
      (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
      ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)

/-- Stage-1 common main term `M₀`. -/
def stage1M0 (R_Q : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  M * (∫ t : ℝ, dispPhi t) *
    ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) *
        (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2

/-- Coprimality helper: if `q.Coprime |a|` and `(k * m : ZMod q) = (a : ZMod q)`,
then both `k.Coprime q` and `m.Coprime q`. -/
theorem coprime_of_mul_eq_zmod {q k m : ℕ} {a : ℤ}
    (hqa : q.Coprime a.natAbs) (heq : ((k * m : ℕ) : ZMod q) = (a : ZMod q)) :
    k.Coprime q ∧ m.Coprime q := by
  have hu_a : IsUnit (a : ZMod q) := isUnit_intCast_zmod_of_coprime hqa
  have hu_km : IsUnit (((k * m : ℕ) : ZMod q)) := heq ▸ hu_a
  have hcop_km : (k * m).Coprime q := (ZMod.isUnit_iff_coprime (k * m) q).mp hu_km
  exact ⟨hcop_km.coprime_mul_right, hcop_km.coprime_mul_left⟩

/-- Exact Stage-1 Cauchy–Schwarz inequality:
`(bilApDisc Qset Kset Mset α β a)^2 ≤ Qset.card * Mset.card * (S₁ - 2 S₂ + S₃)`. -/
theorem stage1_cs_le {R_Q R_M : ℕ} {Q M : ℝ} {Qset Kset Mset : Finset ℕ}
    {α β : ℕ → ℝ} {a : ℤ}
    (hQ : 0 < Q) (hM : 0 < M)
    (hQsub : ∀ q ∈ Qset, q ∈ Finset.Icc 1 R_Q ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ q.Coprime a.natAbs)
    (hMsub : ∀ m ∈ Mset, m ∈ Finset.Icc 1 R_M ∧ M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ |β m| ≤ 1) :
    (bilApDisc Qset Kset Mset α β a) ^ 2 ≤
      (Qset.card : ℝ) * (Mset.card : ℝ) *
        (stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a +
          stage1S3 R_Q R_M Q M Kset α a) := by
  -- Define per-`(q, m)` discrepancy `Δ(q, m)` (only supported on `m.Coprime q`)
  let A_qm : ℕ → ℕ → ℝ := fun q m =>
    ∑ k ∈ Kset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then α k else 0
  let B_q : ℕ → ℝ := fun q =>
    (1 / (Nat.totient q : ℝ)) * ∑ k ∈ Kset.filter (fun k => k.Coprime q), α k
  let Δ : ℕ → ℕ → ℝ := fun q m => if m.Coprime q then A_qm q m - B_q q else 0
  -- Rewrite `bilApDisc` as `∑ (q, m) ∈ Qset ×ˢ Mset, (c q * β m) * Δ q m` with `|c q| = 1`!
  let c_q : ℕ → ℝ := fun q =>
    if 0 ≤ (∑ k ∈ Kset, ∑ m ∈ Mset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then α k * β m else 0) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ k ∈ Kset, ∑ m ∈ Mset, if Nat.Coprime (k * m) q then α k * β m else 0)
    then 1 else -1
  have hdisc_eq : bilApDisc Qset Kset Mset α β a =
      ∑ p ∈ Qset ×ˢ Mset, (c_q p.1 * β p.2) * Δ p.1 p.2 := by
    rw [Finset.sum_product]
    unfold bilApDisc
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqa : q.Coprime a.natAbs := (hQsub q hq).2.2.2
    have hinner :
        (∑ k ∈ Kset, ∑ m ∈ Mset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then α k * β m else 0) -
          (1 / (Nat.totient q : ℝ)) *
            (∑ k ∈ Kset, ∑ m ∈ Mset, if Nat.Coprime (k * m) q then α k * β m else 0) =
        ∑ m ∈ Mset, β m * Δ q m := by
      have h1 : (∑ k ∈ Kset, ∑ m ∈ Mset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then α k * β m else 0) =
          ∑ m ∈ Mset, β m * (if m.Coprime q then A_qm q m else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.Coprime q
        · rw [ite_eq_left hm]; dsimp only [A_qm]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        · rw [ite_eq_right hm, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ite_eq_right fun heq => hm (coprime_of_mul_eq_zmod hqa heq).2
      have h2 : (1 / (Nat.totient q : ℝ)) *
            (∑ k ∈ Kset, ∑ m ∈ Mset, if Nat.Coprime (k * m) q then α k * β m else 0) =
          ∑ m ∈ Mset, β m * (if m.Coprime q then B_q q else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.Coprime q
        · rw [ite_eq_left hm]; dsimp only [B_q]
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hfilt : Kset.filter (fun k => Nat.Coprime (k * m) q) = Kset.filter (fun k => k.Coprime q) := by
            ext k; simp only [Finset.mem_filter]
            exact and_congr_right fun _ => ⟨fun h => h.coprime_mul_right, fun h => h.mul_left hm⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [ite_eq_right hm, mul_zero]
          have h0 : ∑ k ∈ Kset, (if Nat.Coprime (k * m) q then α k * β m else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hm h.coprime_mul_left
          rw [h0, mul_zero]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by
        dsimp only [Δ]
        by_cases hm : m.Coprime q
        · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm]; ring
        · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm]; ring
    have habs : ∀ x : ℝ, |x| = (if 0 ≤ x then (1 : ℝ) else -1) * x := fun x => by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx, ite_eq_left hx, one_mul]
      · rw [abs_of_neg (lt_of_not_ge hx), ite_eq_right hx]; ring
    rw [habs]
    change c_q q * _ = _
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  -- Apply Cauchy–Schwarz on `Qset ×ˢ Mset`!
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Qset ×ˢ Mset)
    (fun p => c_q p.1 * β p.2) (fun p => Δ p.1 p.2)
  rw [← hdisc_eq] at hCS
  have hleft_le : (∑ p ∈ Qset ×ˢ Mset, (c_q p.1 * β p.2) ^ 2) ≤ (Qset.card : ℝ) * (Mset.card : ℝ) := by
    have hpt : ∀ p ∈ Qset ×ˢ Mset, (c_q p.1 * β p.2) ^ 2 ≤ 1 := fun p hp => by
      have hβ1 : |β p.2| ≤ 1 := (hMsub p.2 (Finset.mem_product.mp hp).2).2.2.2
      have hc1 : (c_q p.1) ^ 2 = 1 := by dsimp only [c_q]; split_ifs <;> norm_num
      rw [mul_pow, hc1, one_mul, ← sq_abs]
      nlinarith [abs_nonneg (β p.2)]
    calc (∑ p ∈ Qset ×ˢ Mset, (c_q p.1 * β p.2) ^ 2)
        ≤ ∑ _p ∈ Qset ×ˢ Mset, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((Qset ×ˢ Mset).card : ℝ) := by simp
      _ = (Qset.card : ℝ) * (Mset.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
  -- Upper-bound `∑_{q ∈ Qset, m ∈ Mset} Δ(q, m)^2` by the smoothly-weighted sum on `Icc 1 R_Q × Icc 1 R_M`!
  let Wsum : ℝ :=
    ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      dispPhi ((q : ℝ) / Q) *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q),
          dispPhi ((m : ℝ) / M) * (A_qm q m - B_q q) ^ 2
  have hright_le : (∑ p ∈ Qset ×ˢ Mset, (Δ p.1 p.2) ^ 2) ≤ Wsum := by
    rw [Finset.sum_product]
    have hQfilt : Qset ⊆ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs) := fun q hq =>
      Finset.mem_filter.mpr ⟨(hQsub q hq).1, (hQsub q hq).2.2.2⟩
    have hstep1 : (∑ q ∈ Qset, ∑ m ∈ Mset, (Δ q m) ^ 2) ≤
        ∑ q ∈ Qset, dispPhi ((q : ℝ) / Q) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q),
            dispPhi ((m : ℝ) / M) * (A_qm q m - B_q q) ^ 2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_in : (q : ℝ) / Q ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hQ).mpr (hQsub q hq).2.1, (div_le_iff₀ hQ).mpr (hQsub q hq).2.2.1⟩
      rw [dispPhi_eq_one hq_in, one_mul]
      have hMfilt : Mset.filter (fun m => m.Coprime q) ⊆ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q) :=
        fun m hm => Finset.mem_filter.mpr ⟨(hMsub m (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
      have heq_m : (∑ m ∈ Mset, (Δ q m) ^ 2) =
          ∑ m ∈ Mset.filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M) * (A_qm q m - B_q q) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm => ?_
        dsimp only [Δ]
        by_cases hmc : m.Coprime q
        · have hm_in : (m : ℝ) / M ∈ Set.Icc (1 : ℝ) 2 :=
            ⟨(one_le_div hM).mpr (hMsub m hm).2.1, (div_le_iff₀ hM).mpr (hMsub m hm).2.2.1⟩
          rw [ite_eq_left hmc, ite_eq_left hmc, dispPhi_eq_one hm_in, one_mul]
        · rw [ite_eq_right hmc, ite_eq_right hmc, zero_pow (by decide)]
      rw [heq_m]
      exact Finset.sum_le_sum_of_subset_of_nonneg hMfilt fun m _ _ =>
        mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
    exact hstep1.trans (Finset.sum_le_sum_of_subset_of_nonneg hQfilt fun q _ _ =>
      mul_nonneg (dispPhi_nonneg _) (Finset.sum_nonneg fun m _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)))
  -- Exact identity `Wsum = S₁ - 2 * S₂ + S₃`!
  have hWsum_eq : Wsum =
      stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a +
        stage1S3 R_Q R_M Q M Kset α a := by
    dsimp only [Wsum]
    unfold stage1S1 stage1S2 stage1S3
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqa : q.Coprime a.natAbs := (Finset.mem_filter.mp hq).2
    have hexp : ∀ m : ℕ, dispPhi ((m : ℝ) / M) * (A_qm q m - B_q q) ^ 2 =
        dispPhi ((m : ℝ) / M) * (A_qm q m) ^ 2 -
        2 * (dispPhi ((m : ℝ) / M) * (B_q q * A_qm q m)) +
        dispPhi ((m : ℝ) / M) * (B_q q) ^ 2 := fun m => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hT1 : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M) * (A_qm q m) ^ 2) =
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, α k₁ * α k₂ *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
              ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((m : ℝ) / M) := by
      have hsq : ∀ m : ℕ, dispPhi ((m : ℝ) / M) * (A_qm q m) ^ 2 =
          ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, α k₁ * α k₂ *
            (if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)
             then dispPhi ((m : ℝ) / M) else 0) := fun m => by
        dsimp only [A_qm]
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => by
          by_cases h1 : ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) <;>
          by_cases h2 : ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; ring
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; ring
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1)]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1)]; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmI, _⟩, hc1, hc2⟩; exact ⟨hmI, hc1, hc2⟩
      · rintro ⟨hmI, hc1, hc2⟩; exact ⟨⟨hmI, (coprime_of_mul_eq_zmod hqa hc1).2⟩, hc1, hc2⟩
    have hT2 : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M) * (B_q q * A_qm q m)) =
        B_q q * ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), α k₁ *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((m : ℝ) / M) := by
      have hpt : ∀ m : ℕ, dispPhi ((m : ℝ) / M) * (B_q q * A_qm q m) =
          B_q q * ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), α k₁ *
            (if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) then dispPhi ((m : ℝ) / M) else 0) := fun m => by
        dsimp only [A_qm]
        have hdrop : (∑ k₁ ∈ Kset, if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) then α k₁ else 0) =
            ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) then α k₁ else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₁ _ => by
            by_cases h1 : ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)
            · rw [ite_eq_left h1, ite_eq_left (coprime_of_mul_eq_zmod hqa h1).1]
            · rw [ite_eq_right h1]; split_ifs <;> rfl
        rw [hdrop, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => by split_ifs <;> ring
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmI, _⟩, hc1⟩; exact ⟨hmI, hc1⟩
      · rintro ⟨hmI, hc1⟩; exact ⟨⟨hmI, (coprime_of_mul_eq_zmod hqa hc1).2⟩, hc1⟩
    have hT3 : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M) * (B_q q) ^ 2) =
        (B_q q) ^ 2 * ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hT1, hT2, hT3]
    dsimp only [B_q]
    ring
  rw [← hWsum_eq]
  have hWsum_nn : 0 ≤ Wsum :=
    Finset.sum_nonneg fun q _ => mul_nonneg (dispPhi_nonneg _)
      (Finset.sum_nonneg fun m _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
  exact hCS.trans (mul_le_mul hleft_le hright_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-! ### 3. `S₃ - M₀` bound via `poisson_coprime_sum_bound` -/

/-- `|S₃ - M₀| ≤ C_δ * Kset.card^2 * Q^(δ - 1)` for every `δ > 0`. -/
theorem stage1_S3_sub_M0_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q R_M : ℕ} {Q M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        1 ≤ Q → 0 < M → ⌈3 * Q⌉₊ ≤ R_Q → ⌈3 * M⌉₊ ≤ R_M →
        (∀ k ∈ Kset, |α k| ≤ 1) →
        |stage1S3 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| ≤
          C * (Kset.card : ℝ) ^ 2 * Q ^ (δ - 1) := by
  obtain ⟨Cp, hCp, hpois⟩ := poisson_coprime_sum_bound
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  have hC_pos : 0 < 20 * Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ := by positivity
  refine ⟨20 * Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ, hC_pos, ?_⟩
  intro R_Q R_M Q M Kset α a hQ1 hM hRQ hRM hα1
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  obtain ⟨hF0_eq, _⟩ := fourier_dispPhiS_zero_eq_real
  -- Express `S₃ - M₀` as a single sum over `q ∈ Icc 1 R_Q` with `q.Coprime |a|`!
  have hsub : stage1S3 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a =
      ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
        (dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2) *
          (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
          ((∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
            (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t)) := by
    unfold stage1S3 stage1M0
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)).ne'
    have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq1).ne'
    field_simp [hφ_ne, hq_ne]
  rw [hsub]
  -- Bound each `q`-term; only `q ∈ [Q/2, 5Q/2]` contribute!
  set Q_supp : Finset ℕ := (Finset.Icc 1 R_Q).filter (fun q => Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * Q / 2)
  have hterm : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      |(dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2) *
          (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
          ((∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
            (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t))| ≤
      if q ∈ Q_supp then
        Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2))
      else 0 := fun q hq => by
    have hqI : q ∈ Finset.Icc 1 R_Q := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by linarith [(le_div_iff₀ hQpos).mp hmem.1]
      have hq_hi : (q : ℝ) ≤ 5 * Q / 2 := by linarith [(div_le_iff₀ hQpos).mp hmem.2]
      have hqS : q ∈ Q_supp := Finset.mem_filter.mpr ⟨hqI, hq_lo, hq_hi⟩
      rw [ite_eq_left hqS, abs_mul, abs_mul, abs_div, abs_of_nonneg (dispPhi_nonneg _),
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have hφ_bd : dispPhi ((q : ℝ) / Q) ≤ 1 := dispPhi_le_one _
      have hK_bd : (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 ≤ (Kset.card : ℝ) ^ 2 := by
        have h1 : |∑ k ∈ Kset.filter (fun k => k.Coprime q), α k| ≤ (Kset.card : ℝ) := by
          calc |∑ k ∈ Kset.filter (fun k => k.Coprime q), α k|
              ≤ ∑ k ∈ Kset.filter (fun k => k.Coprime q), |α k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Kset.filter (fun k => k.Coprime q), (1 : ℝ) :=
                Finset.sum_le_sum fun k hk => hα1 k (Finset.mem_filter.mp hk).1
            _ = ((Kset.filter (fun k => k.Coprime q)).card : ℝ) := by simp
            _ ≤ (Kset.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hP_bd : |(∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
            (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t)| ≤
          Cp * (q.divisors.card : ℝ) := by
        have hC := hpois hM hq1 hRM
        have hrew : (∑ m ∈ Finset.Icc 1 R_M, if m.Coprime q then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
            (((M * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 =
            (((∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
              (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t) : ℝ) : ℂ) := by
          rw [hF0_eq, Finset.sum_filter]; push_cast
          congr 1; refine Finset.sum_congr rfl fun m _ => by
            by_cases hm : m.Coprime q
            · rw [ite_eq_left hm, ite_eq_left hm]
            · rw [ite_eq_right hm, ite_eq_right hm, Complex.ofReal_zero]
        rw [hrew, Complex.norm_real, Real.norm_eq_abs] at hC
        exact hC
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hτq : (q.divisors.card : ℝ) ≤ Cτ * (q : ℝ) ^ (δ / 3) := hτ q hq1
      have hqφ : 1 / (Nat.totient q : ℝ) ^ 2 ≤ (q.divisors.card : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
        have h1 := div_totient_le_divisor_card hq1
        have h2 : ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 ≤ (q.divisors.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow] at h2
        calc 1 / (Nat.totient q : ℝ) ^ 2 = ((q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
              field_simp [hqpos.ne']
          _ ≤ (q.divisors.card : ℝ) ^ 2 / (q : ℝ) ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
      have hτ3 : (q.divisors.card : ℝ) ^ 3 / (q : ℝ) ^ 2 ≤ Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (4 * Q ^ (δ - 2)) := by
        have h1 : (q.divisors.card : ℝ) ^ 3 ≤ Cτ ^ 3 * (q : ℝ) ^ δ := by
          have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hτq 3
          rw [mul_pow, ← Real.rpow_mul_natCast hqpos.le] at hp
          simpa [show δ / 3 * ((3 : ℕ) : ℝ) = δ by push_cast; ring] using hp
        have h2 : (q : ℝ) ^ δ ≤ (5 / 2 : ℝ) ^ δ * Q ^ δ := by
          have hr := Real.rpow_le_rpow hqpos.le hq_hi hδ.le
          rw [show 5 * Q / 2 = (5 / 2 : ℝ) * Q by ring, Real.mul_rpow (by norm_num) hQpos.le] at hr
          exact hr
        have h3 : 1 / (q : ℝ) ^ 2 ≤ 4 / Q ^ 2 := by
          have hqsq : (Q / 2) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq_lo 2
          calc 1 / (q : ℝ) ^ 2 ≤ 1 / (Q / 2) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hqsq
            _ = 4 / Q ^ 2 := by ring
        calc (q.divisors.card : ℝ) ^ 3 / (q : ℝ) ^ 2
            = (q.divisors.card : ℝ) ^ 3 * (1 / (q : ℝ) ^ 2) := by ring
          _ ≤ (Cτ ^ 3 * ((5 / 2 : ℝ) ^ δ * Q ^ δ)) * (4 / Q ^ 2) :=
              mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) h3 (by positivity) (by positivity)
          _ = Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (4 * (Q ^ δ / Q ^ (2 : ℝ))) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (4 * Q ^ (δ - 2)) := by rw [← Real.rpow_sub hQpos]
      calc dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2 *
              (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
              |(∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
                (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t)|
          ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (Kset.card : ℝ) ^ 2 * (Cp * (q.divisors.card : ℝ)) := by
            have hstepA : dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2 ≤ 1 / (Nat.totient q : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hφ_bd (sq_nonneg _)
            exact mul_le_mul (mul_le_mul hstepA hK_bd (sq_nonneg _) (by positivity)) hP_bd (abs_nonneg _) (by positivity)
        _ = Cp * (Kset.card : ℝ) ^ 2 * ((1 / (Nat.totient q : ℝ) ^ 2) * (q.divisors.card : ℝ)) := by ring
        _ ≤ Cp * (Kset.card : ℝ) ^ 2 * (((q.divisors.card : ℝ) ^ 2 / (q : ℝ) ^ 2) * (q.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqφ (Nat.cast_nonneg _)) (by positivity)
        _ = Cp * (Kset.card : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ) ^ 2) := by ring
        _ ≤ Cp * (Kset.card : ℝ) ^ 2 * (Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (4 * Q ^ (δ - 2))) :=
            mul_le_mul_of_nonneg_left hτ3 (by positivity)
        _ = Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2)) := by ring
    · rw [dispPhi_eq_zero_of_not_mem hmem, zero_div, zero_mul, zero_mul, abs_zero]
      split_ifs <;> positivity
  have hQsupp_card : (Q_supp.card : ℝ) ≤ 5 * Q := by
    have hsubI : Q_supp ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq => by
      obtain ⟨hqI, _, hqhi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor hqhi⟩
    calc (Q_supp.card : ℝ) ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubI
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
      _ ≤ 5 * Q := by linarith
  calc |∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          (dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2) *
            (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
            ((∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
              (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t))|
      ≤ ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          |(dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ) ^ 2) *
            (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 *
            ((∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => m.Coprime q), dispPhi ((m : ℝ) / M)) -
              (M * (Nat.totient q : ℝ) / (q : ℝ)) * (∫ t : ℝ, dispPhi t))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          if q ∈ Q_supp then Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2)) else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ Q_supp, (Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2))) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ _ => by positivity)
    _ = (Q_supp.card : ℝ) * (Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * Q) * (Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (4 * Q ^ (δ - 2))) :=
        mul_le_mul_of_nonneg_right hQsupp_card (by positivity)
    _ = 20 * Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * (Q ^ (1 : ℝ) * Q ^ (δ - 2)) := by
        rw [Real.rpow_one]; ring
    _ = 20 * Cp * Cτ ^ 3 * (5 / 2 : ℝ) ^ δ * (Kset.card : ℝ) ^ 2 * Q ^ (δ - 1) := by
        rw [← Real.rpow_add hQpos]; ring_nf

/-! ### 4. `S₂ - M₀` bound via 1D Poisson, reciprocity, and 1D incomplete Kloosterman Weil bound -/

/-- Exact Poisson representation of `(S₂ - M₀ : ℂ)` showing `h = 0` matches `M₀` identically. -/
theorem stage1_S2_sub_M0_poisson_eq {R_Q R_M : ℕ} {Q M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ}
    (hM : 0 < M) (hRM : ⌈3 * M⌉₊ ≤ R_M) :
    ((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ) =
      (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
        (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
            ∑' h : ℤ, if h ≠ 0 then
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
            else 0 := by
  obtain ⟨hF0_eq, _⟩ := fourier_dispPhiS_zero_eq_real
  unfold stage1S2 stage1M0
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  let : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hinner :
      (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) -
      (((M / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ)) =
      (((M / (q : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
          ∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
          else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk1c : k₁.Coprime q := (Finset.mem_filter.mp hk₁).2
    let u1 : (ZMod q)ˣ := ZMod.unitOfCoprime k₁ hk1c
    let bZ : ℤ := (((↑u1⁻¹ : ZMod q) * (a : ZMod q)).val : ℤ)
    have hfilt : (Finset.Icc 1 R_M).filter (fun m : ℕ => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)) =
        (Finset.Icc 1 R_M).filter (fun m : ℕ => (m : ℤ) ≡ bZ [ZMOD q]) := by
      ext m; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      dsimp only [bZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hu1_eq : (k₁ : ZMod q) = (u1 : ZMod q) := rfl
      constructor
      · intro hkm
        have h1 : (u1 : ZMod q) * (m : ZMod q) = (a : ZMod q) := by simpa [hu1_eq] using hkm
        have h2 := congr_arg (fun z => (↑u1⁻¹ : ZMod q) * z) h1
        simpa [← mul_assoc] using h2
      · intro hm
        have h2 := congr_arg (fun z => (u1 : ZMod q) * z) hm
        simpa [hu1_eq, ← mul_assoc] using h2
    have hpois := poisson_Icc_modEq dispPhiS
      (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
      hM hq1 hRM bZ
    have hsum_m : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
        (((M / (q : ℝ)) : ℝ) : ℂ) *
          ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) := by
      rw [hfilt]
      have hcast : ∀ m : ℕ, ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) = dispPhiS ((m : ℝ) / M) := fun _ => rfl
      simp_rw [hcast]
      rw [hpois]
      congr 1; refine tsum_congr fun h => ?_
      congr 1
      rw [invPhase_eq_stdAddChar hk1c (a * h), ← stdAddChar_intCast_eq_e q (bZ * h)]
      congr 1
      dsimp only [bZ, u1]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hsum_m]
    have hsumm : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) := by
      set L : ℝ := (q : ℝ) / M
      have hLpos : 0 < L := div_pos hqpos hM
      have hs := (summable_schwartz_fourier_scaled dispPhiS hLpos).norm.mul_left L
      refine Summable.of_norm_bounded hs fun h => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (invPhase_norm_le_one q k₁ (a * h)) (norm_nonneg _)).trans ?_
      rw [mul_one]
      have harg : (h : ℝ) * M / (q : ℝ) = (h : ℝ) / L := by dsimp only [L]; rw [div_div_eq_mul_div]
      rw [harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
        ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    have hsp := hsumm.tsum_eq_add_tsum_ite (0 : ℤ)
    have h0 : 𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * 0) =
        𝓕 (dispPhiS : ℝ → ℂ) 0 := by
      rw [mul_zero, invPhase_zero_right (by omega) hk1c]; simp
    rw [h0] at hsp
    have htail : (∑' h : ℤ, if h = 0 then 0 else
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
        ∑' h : ℤ, if h ≠ 0 then
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
        else 0 := by
      refine tsum_congr fun h => ?_
      by_cases hh : h = 0
      · simp [hh]
      · rw [ite_eq_right hh, ite_eq_left hh]
    rw [hsp, htail]; ring
  have hrew_M0 :
      (M : ℂ) * ((∫ t : ℝ, dispPhi t : ℝ) : ℂ) *
        ((((dispPhi ((q : ℝ) / Q)) : ℂ) / ((q : ℂ) * (Nat.totient q : ℂ))) *
          (∑ k ∈ Kset.filter (fun k => k.Coprime q), (α k : ℂ)) ^ 2) =
      (((dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
        ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
        ((((M / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ))) := by
    rw [hF0_eq]; push_cast
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hφC : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq1).ne'
    field_simp [hqC, hφC]
  have hrew_S2 :
      ((dispPhi ((q : ℝ) / Q) : ℂ) / (Nat.totient q : ℂ)) *
        (∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), (α k₂ : ℂ)) *
        (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
      (((dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
        ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
        (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hrew_S2, hrew_M0, ← mul_sub, hinner]
  set S_tail : ℂ := ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
    ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφC : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq1).ne'
  have hcoeff : (((dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) : ℝ) : ℂ) * (((M / (q : ℝ)) : ℝ) : ℂ) =
      (M : ℂ) * (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) := by
    push_cast; field_simp [hqC, hφC]
  calc (((dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
          ((((M / (q : ℝ)) : ℝ) : ℂ) * S_tail)
      = ((((dispPhi ((q : ℝ) / Q) / (Nat.totient q : ℝ)) : ℝ) : ℂ) * (((M / (q : ℝ)) : ℝ) : ℂ)) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) * S_tail := by ring
    _ = (M : ℂ) * ((((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) * S_tail) := by rw [hcoeff]; ring
    _ = _ := by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]

/-- Truncated oscillatory sum in `S₂ - M₀` over `1 ≤ |h| ≤ H_max`. -/
def stage1S2TruncSum (R_Q H_max : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℂ :=
  (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
      ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
        ∑ h ∈ (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)

/-- Tail bound for truncating `|h| > H_max` in `S₂ - M₀` (using `N = 6` Fourier decay). -/
theorem stage1_S2_trunc_tail_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q R_M H_max : ℕ} {Q M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        1 ≤ Q → 0 < M → 1 ≤ H_max → ⌈3 * M⌉₊ ≤ R_M →
        (∀ k ∈ Kset, |α k| ≤ 1) →
        ‖((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ) -
            stage1S2TruncSum R_Q H_max Q M Kset α a‖ ≤
          C * (Kset.card : ℝ) ^ 2 * Q ^ 6 / (M ^ 5 * (H_max : ℝ) ^ 5) := by
  obtain ⟨Ct, hCt, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS (N := 6) (by decide)
  refine ⟨10000 * Ct, by positivity, ?_⟩
  intro R_Q R_M H_max Q M Kset α a hQ1 hM hH1 hRM hα1
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hHpos : (0 : ℝ) < (H_max : ℝ) := Nat.cast_pos.mpr hH1
  rw [stage1_S2_sub_M0_poisson_eq hM hRM]
  unfold stage1S2TruncSum
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  set Q_supp : Finset ℕ := (Finset.Icc 1 R_Q).filter (fun q => Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * Q / 2)
  set Hset : Finset ℤ := (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0)
  have hterm : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      ‖(((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
            ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
        (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
            ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))‖ ≤
      if q ∈ Q_supp then
        (2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5)
      else 0 := fun q hq => by
    have hqI : q ∈ Finset.Icc 1 R_Q := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by linarith [(le_div_iff₀ hQpos).mp hmem.1]
      have hq_hi : (q : ℝ) ≤ 5 * Q / 2 := by linarith [(div_le_iff₀ hQpos).mp hmem.2]
      have hqS : q ∈ Q_supp := Finset.mem_filter.mpr ⟨hqI, hq_lo, hq_hi⟩
      rw [ite_eq_left hqS, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hφ_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hw_nn : 0 ≤ dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ)) :=
        div_nonneg (dispPhi_nonneg _) (by positivity)
      have hw_le : |dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))| ≤ 2 / Q := by
        rw [abs_of_nonneg hw_nn]
        calc dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))
            ≤ 1 / ((Q / 2) * 1) := div_le_div₀ zero_le_one (dispPhi_le_one _) (by positivity)
              (mul_le_mul hq_lo hφ_ge1 zero_le_one hqpos.le)
          _ = 2 / Q := by ring
      have hk2_le : |∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂| ≤ (Kset.card : ℝ) := by
        calc |∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂|
            ≤ ∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), |α k₂| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k₂ ∈ Kset.filter (fun k => k.Coprime q), (1 : ℝ) :=
              Finset.sum_le_sum fun k hk => hα1 k (Finset.mem_filter.mp hk).1
          _ = ((Kset.filter (fun k => k.Coprime q)).card : ℝ) := by simp
          _ ≤ (Kset.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hαq : 0 < M / (q : ℝ) := div_pos hM hqpos
      have hk1_le :
          ‖∑ k₁ ∈ Kset.filter (fun k => k.Coprime q),
              ((α k₁ : ℂ) * (∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
              (α k₁ : ℂ) * (∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)))‖ ≤
          (Kset.card : ℝ) * (Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))) := by
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ k₁ ∈ Kset.filter (fun k => k.Coprime q),
            ‖(α k₁ : ℂ) * (∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
              (α k₁ : ℂ) * (∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))‖ ≤
              Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ))) := fun k₁ hk₁ => by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hαk : |α k₁| ≤ 1 := hα1 k₁ (Finset.mem_filter.mp hk₁).1
          let c : ℤ → ℂ := fun h => if h ≠ 0 then invPhase q k₁ (a * h) else 0
          have hc1 : ∀ h : ℤ, ‖c h‖ ≤ 1 := fun h => by
            dsimp only [c]; by_cases hh : h ≠ 0
            · rw [ite_eq_left hh]; exact invPhase_norm_le_one q k₁ (a * h)
            · rw [ite_eq_right hh, norm_zero]; exact zero_le_one
          have htr := htrunc hαq zero_le_one hH1 c hc1
          have h1eq : (∑' h : ℤ, if h ≠ 0 then
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) =
              ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h := by
            refine tsum_congr fun h => ?_
            have harg : (h : ℝ) * M / (q : ℝ) = (h : ℝ) * (M / (q : ℝ)) := by ring
            dsimp only [c]; rw [harg]; by_cases hh : h ≠ 0 <;> simp [hh]
          have h2eq : (∑ h ∈ Hset,
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
              ∑ h ∈ Finset.Icc (-(H_max : ℤ)) (H_max : ℤ),
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h := by
            dsimp only [Hset]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun h _ => ?_
            have harg : (h : ℝ) * M / (q : ℝ) = (h : ℝ) * (M / (q : ℝ)) := by ring
            dsimp only [c]; rw [harg]; by_cases hh : h ≠ 0 <;> simp [hh]
          rw [h1eq, h2eq]
          calc |α k₁| * ‖(∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h) -
                  (∑ h ∈ Finset.Icc (-(H_max : ℤ)) (H_max : ℤ),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h)‖
              ≤ 1 * (Ct * 1 * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ (6 - 1) * (1 / (M / (q : ℝ)))) :=
                mul_le_mul hαk htr (norm_nonneg _) zero_le_one
            _ = Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ))) := by norm_num
        calc _ ≤ ∑ _k₁ ∈ Kset.filter (fun k => k.Coprime q),
                (Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))) :=
              Finset.sum_le_sum hpt
          _ = ((Kset.filter (fun k => k.Coprime q)).card : ℝ) *
                (Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Kset.card : ℝ) * (Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
      have hq_pow : ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ))) ≤
          1000 * Q ^ 6 / (M ^ 6 * (H_max : ℝ) ^ 5) := by
        have heq : ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ))) =
            (q : ℝ) ^ 6 / (M ^ 6 * (H_max : ℝ) ^ 5) := by
          field_simp [hM.ne', hqpos.ne', hHpos.ne']
        rw [heq]
        have hq6 : (q : ℝ) ^ 6 ≤ (5 * Q / 2) ^ 6 := pow_le_pow_left₀ hqpos.le hq_hi 6
        have hnum : (5 * Q / 2) ^ 6 ≤ 1000 * Q ^ 6 := by
          have : (5 * Q / 2) ^ 6 = (15625 / 64 : ℝ) * Q ^ 6 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        exact div_le_div_of_nonneg_right (hq6.trans hnum) (by positivity)
      calc _ ≤ (2 / Q) * (Kset.card : ℝ) *
              ((Kset.card : ℝ) * (Ct * (1000 * Q ^ 6 / (M ^ 6 * (H_max : ℝ) ^ 5)))) := by
            refine mul_le_mul (mul_le_mul hw_le hk2_le (abs_nonneg _) (by positivity)) ?_ (norm_nonneg _) (by positivity)
            exact hk1_le.trans (mul_le_mul_of_nonneg_left (by
              calc Ct * ((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))
                  = Ct * (((M / (q : ℝ)) * (H_max : ℝ))⁻¹ ^ 5 * (1 / (M / (q : ℝ)))) := by ring
                _ ≤ Ct * (1000 * Q ^ 6 / (M ^ 6 * (H_max : ℝ) ^ 5)) := mul_le_mul_of_nonneg_left hq_pow hCt.le)
              (Nat.cast_nonneg _))
        _ = (2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5) := by
            field_simp [hQpos.ne', hM.ne', hHpos.ne']; ring
    · simp only [dispPhi_eq_zero_of_not_mem hmem, zero_div, Complex.ofReal_zero, zero_mul, sub_self, norm_zero]
      split_ifs <;> positivity
  have hQsupp_card : (Q_supp.card : ℝ) ≤ 5 * Q := by
    have hsubI : Q_supp ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq => by
      obtain ⟨hqI, _, hqhi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor hqhi⟩
    calc (Q_supp.card : ℝ) ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubI
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
      _ ≤ 5 * Q := by linarith
  calc M * ‖∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          ((((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
            ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
            (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
              ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
          (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
            ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
            (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
              ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)))‖
      ≤ M * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          ‖(((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
            ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
            (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
              ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
          (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
            ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
            (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
              ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM.le
    _ ≤ M * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          if q ∈ Q_supp then (2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hM.le
    _ ≤ M * ∑ _q ∈ Q_supp, ((2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM.le
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ _ => by positivity)
    _ = M * ((Q_supp.card : ℝ) * ((2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * ((5 * Q) * ((2000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 5 / (M ^ 6 * (H_max : ℝ) ^ 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQsupp_card (by positivity)) hM.le
    _ = (10000 * Ct) * (Kset.card : ℝ) ^ 2 * Q ^ 6 / (M ^ 5 * (H_max : ℝ) ^ 5) := by
        field_simp [hM.ne', hHpos.ne']; ring

/-- Elementary divisor-sum multiplication bound:
`∑_{g ∣ |a * h|, g ∣ k} g ≤ (a.natAbs)^2 * ∑_{g ∣ |h|, g ∣ k} g` for `a ≠ 0`, `h ≠ 0`, `1 ≤ k`. -/
theorem sum_common_divisors_mul_le {a h : ℤ} {k : ℕ} (ha : a ≠ 0) (hh : h ≠ 0) :
    (∑ g ∈ (a * h).natAbs.divisors, if g ∣ k then (g : ℝ) else 0) ≤
      (a.natAbs : ℝ) ^ 2 * (∑ g ∈ h.natAbs.divisors, if g ∣ k then (g : ℝ) else 0) := by
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hh_pos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh
  -- Every `g ∣ |a| * |h|` decomposes as `g = g₁ * g₂` with `g₁ = gcd(g, |a|) ∣ |a|` and `g₂ = g / g₁ ∣ |h|`!
  have hmap : ∀ g ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k),
      (g.gcd a.natAbs, g / g.gcd a.natAbs) ∈
        a.natAbs.divisors ×ˢ (h.natAbs.divisors.filter (fun g => g ∣ k)) := fun g hg => by
    obtain ⟨hg_ah, hgk⟩ := Finset.mem_filter.mp hg
    have hgdvd : g ∣ a.natAbs * h.natAbs := by simpa [Int.natAbs_mul] using Nat.dvd_of_mem_divisors hg_ah
    set g₁ := g.gcd a.natAbs
    have hg₁_g : g₁ ∣ g := Nat.gcd_dvd_left g a.natAbs
    have hg₁_a : g₁ ∣ a.natAbs := Nat.gcd_dvd_right g a.natAbs
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right g (by omega)
    set g₂ := g / g₁
    have hg_eq : g₁ * g₂ = g := Nat.mul_div_cancel' hg₁_g
    have hcop : g₂.Coprime (a.natAbs / g₁) := by
      have h1 := Nat.coprime_div_gcd_div_gcd hg₁_pos
      simpa [g₁, g₂] using h1
    have hg₂_ah : g₂ ∣ (a.natAbs / g₁) * h.natAbs := by
      have h1 : g₁ * g₂ ∣ g₁ * ((a.natAbs / g₁) * h.natAbs) := by
        rw [hg_eq, ← mul_assoc, Nat.mul_div_cancel' hg₁_a]; exact hgdvd
      exact (Nat.mul_dvd_mul_iff_left hg₁_pos).mp h1
    have hg₂_h : g₂ ∣ h.natAbs := hcop.dvd_of_dvd_mul_left hg₂_ah
    have hg₂_k : g₂ ∣ k := dvd_trans ⟨g₁, by rw [mul_comm]; exact hg_eq.symm⟩ hgk
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg₁_a, by omega⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg₂_h, by omega⟩, hg₂_k⟩⟩
  have hinj : ∀ x ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k),
      ∀ y ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k),
      (x.gcd a.natAbs, x / x.gcd a.natAbs) = (y.gcd a.natAbs, y / y.gcd a.natAbs) → x = y := by
    intro x _ y _ heq
    have h1 : x.gcd a.natAbs = y.gcd a.natAbs := congrArg Prod.fst heq
    have h2 : x / x.gcd a.natAbs = y / y.gcd a.natAbs := congrArg Prod.snd heq
    calc x = x.gcd a.natAbs * (x / x.gcd a.natAbs) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = y.gcd a.natAbs * (y / y.gcd a.natAbs) := by rw [h2, h1]
      _ = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hsum_le : (∑ g ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k), (g : ℝ)) ≤
      ∑ p ∈ a.natAbs.divisors ×ˢ (h.natAbs.divisors.filter (fun g => g ∣ k)), (p.1 : ℝ) * (p.2 : ℝ) := by
    let φ : ℕ → ℕ × ℕ := fun g => (g.gcd a.natAbs, g / g.gcd a.natAbs)
    calc (∑ g ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k), (g : ℝ))
        = ∑ g ∈ (a * h).natAbs.divisors.filter (fun g => g ∣ k), ((φ g).1 : ℝ) * ((φ g).2 : ℝ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp only [φ]
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left g a.natAbs)).symm
      _ = ∑ p ∈ ((a * h).natAbs.divisors.filter (fun g => g ∣ k)).image φ, (p.1 : ℝ) * (p.2 : ℝ) := by
          symm; exact Finset.sum_image (f := fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) hinj
      _ ≤ ∑ p ∈ a.natAbs.divisors ×ˢ (h.natAbs.divisors.filter (fun g => g ∣ k)), (p.1 : ℝ) * (p.2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => by positivity)
  rw [Finset.sum_product] at hsum_le
  have hprod : (∑ g₁ ∈ a.natAbs.divisors, ∑ g₂ ∈ h.natAbs.divisors.filter (fun g => g ∣ k), (g₁ : ℝ) * (g₂ : ℝ)) =
      (∑ g₁ ∈ a.natAbs.divisors, (g₁ : ℝ)) * (∑ g₂ ∈ h.natAbs.divisors.filter (fun g => g ∣ k), (g₂ : ℝ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hprod] at hsum_le
  have ha_div_le : (∑ g₁ ∈ a.natAbs.divisors, (g₁ : ℝ)) ≤ (a.natAbs : ℝ) ^ 2 := by
    have h1 : ∑ g₁ ∈ a.natAbs.divisors, (g₁ : ℝ) ≤ ∑ _g₁ ∈ a.natAbs.divisors, (a.natAbs : ℝ) :=
      Finset.sum_le_sum fun g₁ hg₁ => by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg₁)
    have h2 : a.natAbs.divisors.card ≤ a.natAbs := by
      have hsub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun g₁ hg₁ =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg₁, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg₁)⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc ∑ g₁ ∈ a.natAbs.divisors, (g₁ : ℝ)
        ≤ (a.natAbs.divisors.card : ℝ) * (a.natAbs : ℝ) := by simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ (a.natAbs : ℝ) * (a.natAbs : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _)
      _ = (a.natAbs : ℝ) ^ 2 := (sq _).symm
  exact hsum_le.trans (mul_le_mul_of_nonneg_right ha_div_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

/-- Exact reciprocity + `s2Weight` identity for the inner `q`-sum at fixed `(k₁, h, L)` (`L ∣ q`). -/
private theorem s2_inner_q_sum_eq_weil_lhs {R_Q k₁ L : ℕ} [NeZero k₁] {Q M : ℝ} {a h : ℤ}
    (hQ : 0 < Q) (hRQ : ⌈3 * Q⌉₊ ≤ R_Q) (hk1 : 1 ≤ k₁) (hL1 : 1 ≤ L) (hLc : L.Coprime k₁) :
    (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
        (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
    (((1 / Q ^ 2 : ℝ) : ℂ)) *
      ∑ x : (ZMod k₁)ˣ,
        ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
          (↑x⁻¹ : ZMod k₁)) *
        (∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
          s2Weight ((h : ℝ) * M / Q) (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * Q)) ((q' : ℝ) / (Q / (L : ℝ)))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hk1pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk1
  set αw : ℝ := (h : ℝ) * M / Q
  set βw : ℝ := ((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * Q)
  set P : ℝ := Q / (L : ℝ)
  have hRHS_eq :
      (∑ x : (ZMod k₁)ˣ,
        ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
          (↑x⁻¹ : ZMod k₁)) *
        (∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
          s2Weight αw βw ((q' : ℝ) / P))) =
      ∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => q'.Coprime k₁),
        ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
          (if hqc : q'.Coprime k₁ then (↑(ZMod.unitOfCoprime q' hqc)⁻¹ : ZMod k₁) else 0)) *
        s2Weight αw βw ((q' : ℝ) / P) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 R_Q).filter (fun q' : ℕ => q'.Coprime k₁))
      (t := (Finset.univ : Finset (ZMod k₁)ˣ))
      (g := fun q' : ℕ => if hqc : q'.Coprime k₁ then ZMod.unitOfCoprime q' hqc else 1)
      (f := fun q' : ℕ =>
        ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
          (if hqc : q'.Coprime k₁ then (↑(ZMod.unitOfCoprime q' hqc)⁻¹ : ZMod k₁) else 0)) *
        s2Weight αw βw ((q' : ℝ) / P))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have hset : (Finset.Icc 1 R_Q).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)) =
        ((Finset.Icc 1 R_Q).filter (fun q' : ℕ => q'.Coprime k₁)).filter
          (fun q' => (if hqc : q'.Coprime k₁ then ZMod.unitOfCoprime q' hqc else 1) = x) := by
      ext q'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqI, hqx⟩
        have hcop : q'.Coprime k₁ := (ZMod.isUnit_iff_coprime q' k₁).mp (hqx ▸ x.isUnit)
        refine ⟨⟨hqI, hcop⟩, ?_⟩
        rw [dite_eq_left hcop]; ext; simpa [ZMod.unitOfCoprime] using hqx
      · rintro ⟨⟨hqI, hcop⟩, hgx⟩
        rw [dite_eq_left hcop] at hgx
        exact ⟨hqI, by rw [← hgx]; simp [ZMod.unitOfCoprime]⟩
    rw [hset]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    obtain ⟨hq1', hgx⟩ := Finset.mem_filter.mp hq'
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hq1'
    rw [dite_eq_left hcop] at hgx ⊢
    rw [hgx]
  rw [hRHS_eq, Finset.mul_sum]
  have hRHS_cut :
      (∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => q'.Coprime k₁),
        (((1 / Q ^ 2 : ℝ) : ℂ)) *
          (ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
            (if hqc : q'.Coprime k₁ then (↑(ZMod.unitOfCoprime q' hqc)⁻¹ : ZMod k₁) else 0)) *
          s2Weight αw βw ((q' : ℝ) / P))) =
      ∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => q'.Coprime k₁ ∧ L * q' ≤ R_Q),
        (((1 / Q ^ 2 : ℝ) : ℂ)) *
          (ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
            (if hqc : q'.Coprime k₁ then (↑(ZMod.unitOfCoprime q' hqc)⁻¹ : ZMod k₁) else 0)) *
          s2Weight αw βw ((q' : ℝ) / P)) := by
    symm
    refine Finset.sum_subset (fun q' hq' => by
      obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hq'
      exact Finset.mem_filter.mpr ⟨h1, h2⟩) ?_
    intro q' hq' hnot
    obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq'
    have hgt : R_Q < L * q' := by
      by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hqI, hcop, Nat.le_of_not_lt hle⟩)
    have hgtR : 5 / 2 < (q' : ℝ) / P := by
      have h3Q : 3 * Q ≤ (R_Q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hRQ)
      have hLq : 3 * Q < (L : ℝ) * (q' : ℝ) := lt_of_le_of_lt h3Q (by exact_mod_cast hgt)
      have hdiv : (q' : ℝ) / P = (L : ℝ) * (q' : ℝ) / Q := by
        dsimp only [P]; field_simp [hQ.ne', hLpos.ne']
      rw [hdiv, lt_div_iff₀ hQ]; linarith
    rw [s2Weight_eq_zero_of_not_mem αw βw (fun hm => by linarith [hm.2]), mul_zero, mul_zero]
  rw [hRHS_cut]
  refine Finset.sum_bij (fun q _ => q / L) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqI, hk1q, hLq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hqI
    have hq_eq : L * (q / L) = q := Nat.mul_div_cancel' hLq
    have hq'_pos : 1 ≤ q / L :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_eq; omega
    have hq'_le : q / L ≤ R_Q := (Nat.div_le_self q L).trans hqR
    have hq'_cop : (q / L).Coprime k₁ := by
      have hcop : (L * (q / L)).Coprime k₁ := by rw [hq_eq]; exact hk1q.symm
      exact hcop.coprime_mul_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'_pos, hq'_le⟩, hq'_cop, hq_eq.le.trans hqR⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2.2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2.2
    rw [← h1, ← h2, heq]
  · intro q' hq'
    obtain ⟨hq'I, hq'c, hLq'R⟩ := Finset.mem_filter.mp hq'
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'I).1
    have hLq'1 : 1 ≤ L * q' := Nat.mul_pos (by omega) (by omega)
    have hk1_Lq' : k₁.Coprime (L * q') := (hLc.mul_left hq'c).symm
    refine ⟨L * q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLq'1, hLq'R⟩, hk1_Lq', dvd_mul_right L q'⟩,
      Nat.mul_div_cancel_left q' (by omega)⟩
  · intro q hq
    obtain ⟨hqI, hk1q, hLq⟩ := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    let : NeZero q := ⟨by omega⟩
    set q' := q / L
    have hq_eq : L * q' = q := Nat.mul_div_cancel' hLq
    have hq'c : q'.Coprime k₁ := by
      have hcop : (L * q').Coprime k₁ := by rw [hq_eq]; exact hk1q.symm
      exact hcop.coprime_mul_left
    have hu_eq : (q' : ℝ) / P = (q : ℝ) / Q := by
      have hqR : (L : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
      dsimp only [P]; field_simp [hQ.ne', hLpos.ne']; linarith
    rw [hu_eq, invPhase_eq_stdAddChar hk1q (a * h), dite_eq_left hq'c]
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · unfold s2Weight
      rw [ite_eq_left hmem]
      have hrecip := crossCuspExp_reciprocity hk1q (a * h)
      have hphase :
          ZMod.stdAddChar (((a * h : ℤ) : ZMod q) * (↑(ZMod.unitOfCoprime k₁ hk1q)⁻¹ : ZMod q)) =
          crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) *
            ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
              (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁)) := by
        have hunit : (ZMod.unitOfCoprime q hk1q.symm)⁻¹ =
            (ZMod.unitOfCoprime L hLc)⁻¹ * (ZMod.unitOfCoprime q' hq'c)⁻¹ := by
          have hmul : ZMod.unitOfCoprime q hk1q.symm =
              ZMod.unitOfCoprime L hLc * ZMod.unitOfCoprime q' hq'c := by
            ext; simp only [Units.val_mul, ZMod.coe_unitOfCoprime]
            have hcast : (q : ZMod k₁) = ((L * q' : ℕ) : ZMod k₁) := congrArg Nat.cast hq_eq.symm
            simpa [Nat.cast_mul] using hcast
          rw [hmul, mul_inv, mul_comm]
        have hcancel :
            ZMod.stdAddChar (((a * h : ℤ) : ZMod k₁) * (↑(ZMod.unitOfCoprime q hk1q.symm)⁻¹ : ZMod k₁)) *
              ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
                (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁)) = 1 := by
          rw [← AddChar.map_add_eq_mul, hunit, Units.val_mul]
          have hzero : ((a * h : ℤ) : ZMod k₁) *
                ((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁)) +
              (↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁) *
                (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁) = 0 := by push_cast; ring
          rw [hzero, AddChar.map_zero_eq_one]
        calc ZMod.stdAddChar (((a * h : ℤ) : ZMod q) * (↑(ZMod.unitOfCoprime k₁ hk1q)⁻¹ : ZMod q))
            = ZMod.stdAddChar (((a * h : ℤ) : ZMod q) * (↑(ZMod.unitOfCoprime k₁ hk1q)⁻¹ : ZMod q)) * 1 :=
              (mul_one _).symm
          _ = (ZMod.stdAddChar (((a * h : ℤ) : ZMod q) * (↑(ZMod.unitOfCoprime k₁ hk1q)⁻¹ : ZMod q)) *
                ZMod.stdAddChar (((a * h : ℤ) : ZMod k₁) * (↑(ZMod.unitOfCoprime q hk1q.symm)⁻¹ : ZMod k₁))) *
                ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
                  (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁)) := by rw [← hcancel]; ring
          _ = crossCuspExp (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ))) *
                ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) *
                  (↑(ZMod.unitOfCoprime q' hq'c)⁻¹ : ZMod k₁)) := by rw [hrecip]
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have harg1 : αw / ((q : ℝ) / Q) = (h : ℝ) * M / (q : ℝ) := by
        dsimp only [αw]; field_simp [hQ.ne', hqpos.ne']
      have harg2 : βw / ((q : ℝ) / Q) = ((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * (q : ℝ)) := by
        dsimp only [βw]; field_simp [hQ.ne', hk1pos.ne', hqpos.ne']
      have hfac : dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2 =
          (1 / Q ^ 2) * (((q : ℝ) / Q)⁻¹ ^ 2 * dispPhi ((q : ℝ) / Q)) := by
        field_simp [hQ.ne', hqpos.ne']
      rw [harg1, harg2, hphase, hfac]
      push_cast; ring
    · rw [dispPhi_eq_zero_of_not_mem hmem, s2Weight_eq_zero_of_not_mem αw βw hmem]
      simp

/-- Algebraic expansion & sum-swap of `stage1S2TruncSum` moving `q` innermost. -/
private theorem stage1S2TruncSum_eq_swapped {R_Q H_max : ℕ} {Q K M : ℝ} {Kset : Finset ℕ}
    {α : ℕ → ℝ} {a : ℤ} (ha : a ≠ 0) (hQ1 : 1 ≤ Q) (hK1 : 1 ≤ K)
    (hKsub : ∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) :
    stage1S2TruncSum R_Q H_max Q M Kset α a =
      (M : ℂ) * ∑ k₁ ∈ Kset, (α k₁ : ℂ) *
        ∑ k₂ ∈ Kset, (α k₂ : ℂ) *
          ∑ d ∈ k₂.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
              ∑ e ∈ (Finset.Icc 1 ⌊5 * Q / 2⌋₊).filter Squarefree, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                ∑ h ∈ (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0),
                  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ Nat.lcm e (Nat.lcm d g_a) ∣ q),
                    (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  set Q_hi : ℕ := ⌊5 * Q / 2⌋₊
  let Hset : Finset ℤ := (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0)
  let Eset : Finset ℕ := (Finset.Icc 1 Q_hi).filter Squarefree
  unfold stage1S2TruncSum
  congr 1
  have hq_expand :
      (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
        (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
          ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
            ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
      ∑ q ∈ Finset.Icc 1 R_Q,
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, ∑ d ∈ k₂.divisors, ∑ g_a ∈ a.natAbs.divisors, ∑ e ∈ Eset, ∑ h ∈ Hset,
          if k₁.Coprime q ∧ Nat.lcm e (Nat.lcm d g_a) ∣ q then
            (α k₁ : ℂ) * (α k₂ : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
              (ArithmeticFunction.moebius g_a : ℂ) * (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
              ((((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hqI => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hq_le_Qhi : q ≤ Q_hi := Nat.le_floor (by linarith [(div_le_iff₀ hQpos).mp hmem.2])
      have htot : (((q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
          ∑ e ∈ Eset, if e ∣ q then (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) else 0 := by
        rw [totient_ratio_eq_sum_sqf hq1]
        push_cast
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [Eset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨heq, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos heq (by omega), (Nat.le_of_dvd (by omega) heq).trans hq_le_Qhi⟩, hsq⟩, heq⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, heq⟩
          exact ⟨⟨heq, by omega⟩, hsq⟩
      have hmob_a : (if q.Coprime a.natAbs then (1 : ℂ) else 0) =
          ∑ g_a ∈ a.natAbs.divisors, if g_a ∣ q then (ArithmeticFunction.moebius g_a : ℂ) else 0 :=
        sum_moebius_coprime_indicator hq1 ha_pos
      have hk2_eq : ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) =
          ∑ k₂ ∈ Kset, (α k₂ : ℂ) * ∑ d ∈ k₂.divisors, if d ∣ q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
        push_cast; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        have hk2_1 : 1 ≤ k₂ := by
          have : (1 : ℝ) ≤ (k₂ : ℝ) := hK1.trans (hKsub k₂ hk₂).1
          exact_mod_cast this
        rw [← sum_moebius_coprime_indicator hq1 hk2_1]
        by_cases hc : k₂.Coprime q
        · rw [ite_eq_left hc, ite_eq_left hc.symm, mul_one]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm), mul_zero]
      have hratio : (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) =
          (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) * (((q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [hqpos.ne']
      have hLHS_mul :
          (if q.Coprime a.natAbs then
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) : ℝ) : ℂ) *
              ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
              ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁ : ℂ) *
                ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
           else 0) =
          ∑ k₁ ∈ Kset, (if k₁.Coprime q then (α k₁ : ℂ) else 0) *
            (((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
              ((if q.Coprime a.natAbs then (1 : ℂ) else 0) *
                ((((q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
                  ∑ h ∈ Hset, (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)))) := by
        rw [hratio]
        by_cases hc : q.Coprime a.natAbs
        · rw [ite_eq_left hc, ite_eq_left hc, Finset.mul_sum]
          have hfk1 : (∑ k₁ ∈ Kset.filter (fun k => k.Coprime q),
              (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) * (((q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
                ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
                ((α k₁ : ℂ) * ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))) =
              ∑ k₁ ∈ Kset, if k₁.Coprime q then
                (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) * (((q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
                  ((∑ k₂ ∈ Kset.filter (fun k => k.Coprime q), α k₂ : ℝ) : ℂ) *
                  ((α k₁ : ℂ) * ∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))
              else 0 := Finset.sum_filter _ _
          rw [hfk1]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          by_cases hk1 : k₁.Coprime q
          · rw [ite_eq_left hk1, ite_eq_left hk1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          · simp [hk1]
        · rw [ite_eq_right hc, ite_eq_right hc]
          symm; refine Finset.sum_eq_zero fun k₁ _ => by simp
      rw [hLHS_mul, hk2_eq, hmob_a, htot]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g_a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hlcm : (k₁.Coprime q ∧ Nat.lcm e (Nat.lcm d g_a) ∣ q) ↔
          (k₁.Coprime q ∧ d ∣ q ∧ g_a ∣ q ∧ e ∣ q) := by
        rw [Nat.lcm_dvd_iff, Nat.lcm_dvd_iff]; tauto
      by_cases h1 : k₁.Coprime q <;> by_cases h2 : d ∣ q <;> by_cases h3 : g_a ∣ q <;> by_cases h4 : e ∣ q
      · rw [ite_eq_left (hlcm.mpr ⟨h1, h2, h3, h4⟩), ite_eq_left h1, ite_eq_left h2,
          ite_eq_left h3, ite_eq_left h4]; ring
      all_goals
        have hnot : ¬ (k₁.Coprime q ∧ Nat.lcm e (Nat.lcm d g_a) ∣ q) := fun h' => by
          have := hlcm.mp h'; tauto
        rw [ite_eq_right hnot]
        simp [h1, h2, h3, h4]
    · rw [dispPhi_eq_zero_of_not_mem hmem]
      simp only [zero_div, Complex.ofReal_zero, zero_mul, ite_self]
      symm
      refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
        Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun g_a _ =>
          Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => by
            split_ifs <;> simp
  rw [hq_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g_a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by
    by_cases hc : k₁.Coprime q ∧ Nat.lcm e (Nat.lcm d g_a) ∣ q
    · rw [ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc]; ring

/-- Inner `(h, q)` sum bound for `stage1_S2_osc_bound` via `s2_osc_1d_weil_bound`. -/
private theorem stage1_S2_inner_hq_bound {Cw : ℝ} (hCw : 0 < Cw)
    (hweil : ∀ {α β P : ℝ} {k₁ L R_P : ℕ} [NeZero k₁] {E : ℤ},
      |β| ≤ 1 → 0 < P → 1 ≤ k₁ → (hL : L.Coprime k₁) → E ≠ 0 → ⌈3 * P⌉₊ ≤ R_P →
      ‖∑ x : (ZMod k₁)ˣ,
          ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hL)⁻¹ : ZMod k₁) * (E : ZMod k₁)) * (↑x⁻¹ : ZMod k₁)) *
            (∑ q' ∈ (Finset.Icc 1 R_P).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
              s2Weight α β ((q' : ℝ) / P))‖ ≤
        (Cw / (1 + |α|) ^ 4) *
          ((P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) +
            (k₁.divisors.card : ℝ) * Real.sqrt (E.natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ)))
    {R_Q H_max k₁ L : ℕ} {Q K M : ℝ} {a : ℤ}
    (ha : a ≠ 0) (hQ1 : 1 ≤ Q) (hK1 : 1 ≤ K) (hM : 0 < M) (hRQ : ⌈3 * Q⌉₊ ≤ R_Q)
    (hH_le : (H_max : ℝ) ≤ K * Q / (a.natAbs : ℝ))
    (hk1_lo : K ≤ (k₁ : ℝ)) (hk1_hi : (k₁ : ℝ) ≤ 2 * K) (hL1 : 1 ≤ L) :
    ‖∑ h ∈ (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0),
        ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
          (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)‖ ≤
      (8 * Cw / (M * Q)) * (a.natAbs : ℝ) ^ 2 * (k₁.divisors.card : ℝ) *
        (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hk1_1 : 1 ≤ k₁ := by exact_mod_cast hK1.trans hk1_lo
  let : NeZero k₁ := ⟨by omega⟩
  let Hset : Finset ℤ := (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0)
  by_cases hLc : L.Coprime k₁
  · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hPpos : 0 < Q / (L : ℝ) := div_pos hQpos hLpos
    have hRP : ⌈3 * (Q / (L : ℝ))⌉₊ ≤ R_Q := by
      have h1 : 3 * (Q / (L : ℝ)) ≤ 3 * Q := by
        have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have : Q / (L : ℝ) ≤ Q := div_le_self hQpos.le hLge1
        linarith
      exact (Nat.ceil_mono h1).trans hRQ
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ h ∈ Hset,
        ‖∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
            (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)‖ ≤
          ((Cw / Q ^ 2) * (a.natAbs : ℝ) ^ 2 * (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K))) *
            ((1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
              (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) := fun h hh => by
      have hne : h ≠ 0 := (Finset.mem_filter.mp hh).2
      have hhI : -(H_max : ℤ) ≤ h ∧ h ≤ (H_max : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      have habs_h : |(h : ℝ)| ≤ (H_max : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hhI.1, by exact_mod_cast hhI.2⟩
      have hβ : |((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * Q)| ≤ 1 := by
        have hk1Q_pos : 0 < (k₁ : ℝ) * Q := by positivity
        rw [abs_div, abs_of_pos hk1Q_pos, div_le_one hk1Q_pos]
        have habs_a : |(a : ℝ)| = (a.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have habs_ah : |((a * h : ℤ) : ℝ)| = (a.natAbs : ℝ) * |(h : ℝ)| := by
          push_cast; rw [abs_mul, habs_a]
        rw [habs_ah]
        calc (a.natAbs : ℝ) * |(h : ℝ)| ≤ (a.natAbs : ℝ) * (H_max : ℝ) :=
              mul_le_mul_of_nonneg_left habs_h (Nat.cast_nonneg _)
          _ ≤ (a.natAbs : ℝ) * (K * Q / (a.natAbs : ℝ)) :=
              mul_le_mul_of_nonneg_left hH_le (Nat.cast_nonneg _)
          _ = K * Q := by field_simp [(Nat.cast_pos.mpr ha_pos).ne']
          _ ≤ (k₁ : ℝ) * Q := mul_le_mul_of_nonneg_right hk1_lo hQpos.le
      rw [s2_inner_q_sum_eq_weil_lhs hQpos hRQ hk1_1 hL1 hLc, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / Q ^ 2)]
      have hEne : -(a * h) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hne)
      have hw := hweil (α := (h : ℝ) * M / Q) (β := ((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * Q))
        (P := Q / (L : ℝ)) (k₁ := k₁) (L := L) (R_P := R_Q) (E := -(a * h))
        hβ hPpos hk1_1 hLc hEne hRP
      have hnatAbs_neg : (-(a * h)).natAbs = (a * h).natAbs := Int.natAbs_neg _
      rw [hnatAbs_neg] at hw
      set S_ah : ℝ := ∑ g ∈ (a * h).natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0
      have hS_ah_nn : 0 ≤ S_ah := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hsqrt_le : Real.sqrt ((a * h).natAbs.gcd k₁ : ℝ) ≤ S_ah := by
        set g0 := (a * h).natAbs.gcd k₁
        have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_right _ hk1_1
        have hg0_mem : g0 ∈ (a * h).natAbs.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, Int.natAbs_ne_zero.mpr (mul_ne_zero ha hne)⟩
        have hg0_le : (g0 : ℝ) ≤ S_ah := by
          have h1 := Finset.single_le_sum (f := fun g => if g ∣ k₁ then (g : ℝ) else 0)
            (fun _ _ => by split_ifs <;> positivity) hg0_mem
          rwa [ite_eq_left (Nat.gcd_dvd_right _ _)] at h1
        have hsq : Real.sqrt (g0 : ℝ) ≤ (g0 : ℝ) := by
          have h1 : (1 : ℝ) ≤ (g0 : ℝ) := by exact_mod_cast hg0_pos
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        exact hsq.trans hg0_le
      have hPLk : (Q / (L : ℝ)) / (k₁ : ℝ) ≤ Q / K := by
        have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        calc (Q / (L : ℝ)) / (k₁ : ℝ) = Q / ((L : ℝ) * (k₁ : ℝ)) := by rw [div_div]
          _ ≤ Q / (1 * K) := div_le_div_of_nonneg_left hQpos.le (by positivity)
              (mul_le_mul hLge1 hk1_lo hKpos.le (by positivity))
          _ = Q / K := by ring
      have hsqrt_k1 : Real.sqrt (k₁ : ℝ) ≤ Real.sqrt (2 * K) := Real.sqrt_le_sqrt hk1_hi
      have hcomb :
          ((Q / (L : ℝ)) / (k₁ : ℝ)) * S_ah +
            (k₁.divisors.card : ℝ) * Real.sqrt ((a * h).natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ) ≤
          (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) * S_ah := by
        have h1 : ((Q / (L : ℝ)) / (k₁ : ℝ)) * S_ah ≤ (Q / K) * S_ah :=
          mul_le_mul_of_nonneg_right hPLk hS_ah_nn
        have h2 : (k₁.divisors.card : ℝ) * Real.sqrt ((a * h).natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ) ≤
            ((k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) * S_ah := by
          calc (k₁.divisors.card : ℝ) * Real.sqrt ((a * h).natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ)
              = ((k₁.divisors.card : ℝ) * Real.sqrt (k₁ : ℝ)) * Real.sqrt ((a * h).natAbs.gcd k₁ : ℝ) := by ring
            _ ≤ ((k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) * S_ah :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_k1 (Nat.cast_nonneg _)) hsqrt_le
                  (Real.sqrt_nonneg _) (by positivity)
        exact (add_le_add h1 h2).trans (le_of_eq (by ring))
      have harg_pow : 1 / (1 + |(h : ℝ) * M / Q|) ^ 4 ≤ 1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2 := by
        have heq : |(h : ℝ) * M / Q| = (M / Q) * |(h : ℝ)| := by
          rw [show (h : ℝ) * M / Q = (M / Q) * (h : ℝ) by ring, abs_mul, abs_of_pos (div_pos hM hQpos)]
        rw [heq]
        have hge1 : 1 ≤ 1 + (M / Q) * |(h : ℝ)| := by linarith [mul_nonneg (div_pos hM hQpos).le (abs_nonneg (h : ℝ))]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hge1 (by decide))
      have hS_ah_le := sum_common_divisors_mul_le (k := k₁) ha hne
      calc (1 / Q ^ 2) *
            ‖∑ x : (ZMod k₁)ˣ,
              ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hLc)⁻¹ : ZMod k₁) * ((-(a * h) : ℤ) : ZMod k₁)) * (↑x⁻¹ : ZMod k₁)) *
              (∑ q' ∈ (Finset.Icc 1 R_Q).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
                s2Weight ((h : ℝ) * M / Q) (((a * h : ℤ) : ℝ) / ((k₁ : ℝ) * Q)) ((q' : ℝ) / (Q / (L : ℝ))))‖
          ≤ (1 / Q ^ 2) * ((Cw / (1 + |(h : ℝ) * M / Q|) ^ 4) *
              ((Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) * S_ah)) :=
            mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))) (by positivity)
        _ = (Cw / Q ^ 2) * (1 / (1 + |(h : ℝ) * M / Q|) ^ 4) *
              (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) * S_ah := by ring
        _ ≤ (Cw / Q ^ 2) * (1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
              (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) *
              ((a.natAbs : ℝ) ^ 2 * (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) := by
            refine mul_le_mul ?_ hS_ah_le hS_ah_nn (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left harg_pow (by positivity)) (by positivity)
        _ = ((Cw / Q ^ 2) * (a.natAbs : ℝ) ^ 2 * (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K))) *
              ((1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
                (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) := by ring
    obtain ⟨hs_div, hbd_div⟩ := tsum_nonzero_div_inv_sq_le hk1_1 (div_pos hM hQpos)
    have hfin_le_tsum :
        (∑ h ∈ Hset, (1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
            (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) ≤
        8 * (k₁.divisors.card : ℝ) / (M / Q) := by
      have hrew : (∑ h ∈ Hset, (1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
            (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) =
          ∑ h ∈ Hset, if h ≠ 0 then (1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
            (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0) else 0 :=
        Finset.sum_congr rfl fun h hh => (ite_eq_left (Finset.mem_filter.mp hh).2).symm
      rw [hrew]
      exact (hs_div.sum_le_tsum Hset (fun h _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        · exact le_rfl)).trans hbd_div
    calc ∑ h ∈ Hset, ‖∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
            (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)‖
        ≤ ∑ h ∈ Hset, ((Cw / Q ^ 2) * (a.natAbs : ℝ) ^ 2 * (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K))) *
            ((1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
              (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0)) := Finset.sum_le_sum hpt
      _ = ((Cw / Q ^ 2) * (a.natAbs : ℝ) ^ 2 * (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K))) *
            ∑ h ∈ Hset, (1 / (1 + (M / Q) * |(h : ℝ)|) ^ 2) *
              (∑ g ∈ h.natAbs.divisors, if g ∣ k₁ then (g : ℝ) else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((Cw / Q ^ 2) * (a.natAbs : ℝ) ^ 2 * (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K))) *
            (8 * (k₁.divisors.card : ℝ) / (M / Q)) :=
          mul_le_mul_of_nonneg_left hfin_le_tsum (by positivity)
      _ = (8 * Cw / (M * Q)) * (a.natAbs : ℝ) ^ 2 * (k₁.divisors.card : ℝ) *
            (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) := by
          field_simp [hQpos.ne', hM.ne']
  · have hzero : (∑ h ∈ Hset,
        ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
          (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) = 0 := by
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨_, hk1q, hLq⟩ := Finset.mem_filter.mp hq
      exact absurd (hk1q.symm.coprime_dvd_left hLq) hLc
    rw [hzero, norm_zero]; positivity

/-- Main oscillatory bound for `stage1S2TruncSum` via Möbius + `q / φ(q)` + `s2_osc_1d_weil_bound`. -/
theorem stage1_S2_osc_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q H_max : ℕ} {Q K M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        a ≠ 0 → 1 ≤ Q → 1 ≤ K → 0 < M → ⌈3 * Q⌉₊ ≤ R_Q →
        (H_max : ℝ) ≤ K * Q / (a.natAbs : ℝ) →
        (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        ‖stage1S2TruncSum R_Q H_max Q M Kset α a‖ ≤
          C * (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) := by
  obtain ⟨Cw, hCw, hweil⟩ := s2_osc_1d_weil_bound
  obtain ⟨Cφ, hCφ, hsum_φ⟩ := sum_inv_totient_le_rpow hδ
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  set C0 : ℝ := 512 * Cw * Cφ * Cτ ^ 3 * (3 : ℝ) ^ δ * (2 : ℝ) ^ δ
  refine ⟨C0, by dsimp only [C0]; positivity, ?_⟩
  intro R_Q H_max Q K M Kset α a ha hQ1 hK1 hM hRQ hH_le hKsub
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  set Q_hi : ℕ := ⌊5 * Q / 2⌋₊
  have hQhi_ge1 : 1 ≤ Q_hi := Nat.one_le_floor_iff _ |>.mpr (by linarith)
  have hQhi_le : (Q_hi : ℝ) ≤ 3 * Q := (Nat.floor_le (by positivity)).trans (by linarith)
  let Hset : Finset ℤ := (Finset.Icc (-(H_max : ℤ)) (H_max : ℤ)).filter (fun h => h ≠ 0)
  let Eset : Finset ℕ := (Finset.Icc 1 Q_hi).filter Squarefree
  rw [stage1S2TruncSum_eq_swapped ha hQ1 hK1 hKsub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hM]
  let innerHQ : ℕ → ℕ → ℂ := fun k₁ L =>
    ∑ h ∈ Hset, ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => k₁.Coprime q ∧ L ∣ q),
      (((dispPhi ((q : ℝ) / Q) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
  have hhq_bd : ∀ (k₁ : ℕ), k₁ ∈ Kset → ∀ (L : ℕ), 1 ≤ L →
      ‖innerHQ k₁ L‖ ≤
        (8 * Cw / (M * Q)) * (a.natAbs : ℝ) ^ 2 * (k₁.divisors.card : ℝ) *
          (Q / K + (k₁.divisors.card : ℝ) * Real.sqrt (2 * K)) := fun k₁ hk₁ L hL1 =>
    stage1_S2_inner_hq_bound hCw hweil ha hQ1 hK1 hM hRQ hH_le (hKsub k₁ hk₁).1 (hKsub k₁ hk₁).2.1 hL1
  -- Step 3: Triangle inequality over `k₁, k₂, d, g_a, e` using `innerHQ`!
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk => by
      have h1 : 1 ≤ k := by exact_mod_cast hK1.trans (hKsub k hk).1
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hE_sum : ∑ e ∈ Eset, ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖ ≤ Cφ * (3 : ℝ) ^ δ * Q ^ δ := by
    have h1 : ∑ e ∈ Eset, ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖ ≤
        ∑ e ∈ Finset.Icc 1 Q_hi, 1 / (Nat.totient e : ℝ) := by
      have heq : ∀ e ∈ Eset, ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖ = 1 / (Nat.totient e : ℝ) := fun e _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [Finset.sum_congr rfl heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    calc _ ≤ Cφ * (Q_hi : ℝ) ^ δ := h1.trans (hsum_φ Q_hi hQhi_ge1)
      _ ≤ Cφ * (3 * Q) ^ δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hQhi_le hδ.le) hCφ.le
      _ = Cφ * (3 : ℝ) ^ δ * Q ^ δ := by rw [Real.mul_rpow (by norm_num) hQpos.le]; ring
  have hga_card : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs : ℝ) := by
    have hsub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun g hg =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hτ_k : ∀ k ∈ Kset, (k.divisors.card : ℝ) ≤ Cτ * (2 : ℝ) ^ (δ / 3) * K ^ (δ / 3) := fun k hk => by
    have hk1 : 1 ≤ k := by exact_mod_cast hK1.trans (hKsub k hk).1
    calc (k.divisors.card : ℝ) ≤ Cτ * (k : ℝ) ^ (δ / 3) := hτ k hk1
      _ ≤ Cτ * (2 * K) ^ (δ / 3) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hKsub k hk).2.1 (by positivity)) hCτ.le
      _ = Cτ * (2 : ℝ) ^ (δ / 3) * K ^ (δ / 3) := by rw [Real.mul_rpow (by norm_num) hKpos.le]; ring
  set B_tau : ℝ := Cτ * (2 : ℝ) ^ (δ / 3) * K ^ (δ / 3)
  set B_hq : ℝ := (8 * Cw / (M * Q)) * (a.natAbs : ℝ) ^ 2 * B_tau * (Q / K + B_tau * Real.sqrt (2 * K))
  have hB_tau_nn : 0 ≤ B_tau := by dsimp only [B_tau]; positivity
  have hB_hq_nn : 0 ≤ B_hq := by dsimp only [B_hq]; positivity
  have houter :
      ‖∑ k₁ ∈ Kset, (α k₁ : ℂ) * ∑ k₂ ∈ Kset, (α k₂ : ℂ) *
          ∑ d ∈ k₂.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
              ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
      (2 * K) * (2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := by
    refine (norm_sum_le _ _).trans ?_
    have hk1_step : ∀ k₁ ∈ Kset,
        ‖(α k₁ : ℂ) * ∑ k₂ ∈ Kset, (α k₂ : ℂ) *
            ∑ d ∈ k₂.divisors, (ArithmeticFunction.moebius d : ℂ) *
              ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
                ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                  innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
          (2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := fun k₁ hk₁ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hKsub k₁ hk₁).2.2 (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hτk1 : (k₁.divisors.card : ℝ) ≤ B_tau := hτ_k k₁ hk₁
      have hhq1 : ∀ L : ℕ, 1 ≤ L → ‖innerHQ k₁ L‖ ≤ B_hq := fun L hL1 => by
        refine (hhq_bd k₁ hk₁ L hL1).trans ?_
        dsimp only [B_hq]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hτk1 (by positivity)
        · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hτk1 (Real.sqrt_nonneg _))
      refine (norm_sum_le _ _).trans ?_
      have hk2_step : ∀ k₂ ∈ Kset,
          ‖(α k₂ : ℂ) * ∑ d ∈ k₂.divisors, (ArithmeticFunction.moebius d : ℂ) *
              ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
                ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                  innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
            B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := fun k₂ hk₂ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (hKsub k₂ hk₂).2.2 (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_sum_le _ _).trans ?_
        have hd_step : ∀ d ∈ k₂.divisors,
            ‖(ArithmeticFunction.moebius d : ℂ) *
                ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
                  ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                    innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
              (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := fun d hd => by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (norm_moebius_le_one d) (norm_nonneg _)).trans ?_
          rw [one_mul]
          refine (norm_sum_le _ _).trans ?_
          have hga_step : ∀ g_a ∈ a.natAbs.divisors,
              ‖(ArithmeticFunction.moebius g_a : ℂ) *
                  ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                    innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
                (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := fun g_a hga => by
            rw [norm_mul]
            refine (mul_le_mul_of_nonneg_right (norm_moebius_le_one g_a) (norm_nonneg _)).trans ?_
            rw [one_mul]
            refine (norm_sum_le _ _).trans ?_
            have he_step : ∀ e ∈ Eset,
                ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) * innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖ ≤
                  ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖ * B_hq := fun e he => by
              rw [norm_mul]
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
              have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
              have hga1 : 1 ≤ g_a := Nat.pos_of_mem_divisors hga
              have hL1 : 1 ≤ Nat.lcm e (Nat.lcm d g_a) :=
                Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
              exact mul_le_mul_of_nonneg_left (hhq1 _ hL1) (norm_nonneg _)
            calc _ ≤ ∑ e ∈ Eset, ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖ * B_hq := Finset.sum_le_sum he_step
              _ = (∑ e ∈ Eset, ‖(((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ)‖) * B_hq := (Finset.sum_mul _ _ _).symm
              _ ≤ (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := mul_le_mul_of_nonneg_right hE_sum hB_hq_nn
          calc _ ≤ ∑ _g_a ∈ a.natAbs.divisors, ((Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := Finset.sum_le_sum hga_step
            _ = (a.natAbs.divisors.card : ℝ) * ((Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (a.natAbs : ℝ) * ((Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
                mul_le_mul_of_nonneg_right hga_card (by positivity)
            _ = (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := by ring
        calc _ ≤ ∑ _d ∈ k₂.divisors, ((a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := Finset.sum_le_sum hd_step
          _ = (k₂.divisors.card : ℝ) * ((a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ B_tau * ((a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
              mul_le_mul_of_nonneg_right (hτ_k k₂ hk₂) (by positivity)
          _ = B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := by ring
      calc _ ≤ ∑ _k₂ ∈ Kset, (B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := Finset.sum_le_sum hk2_step
        _ = (Kset.card : ℝ) * (B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * K) * (B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
            mul_le_mul_of_nonneg_right hKcard (by positivity)
        _ = (2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := by ring
    calc _ ≤ ∑ _k₁ ∈ Kset, ((2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
          Finset.sum_le_sum hk1_step
      _ = (Kset.card : ℝ) * ((2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * K) * ((2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
          mul_le_mul_of_nonneg_right hKcard (by positivity)
      _ = (2 * K) * (2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq := by ring
  -- Step 4: Clean algebra multiplying by `M`!
  have h1Cτ : 1 ≤ Cτ := by
    have h1 := hτ 1 le_rfl
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact h1
  have hBtau_ge1 : 1 ≤ B_tau := by
    dsimp only [B_tau]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ / 3) := Real.one_le_rpow (by norm_num) (by positivity)
    have hKge1 : (1 : ℝ) ≤ K ^ (δ / 3) := Real.one_le_rpow hK1 (by positivity)
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ Cτ * (2 : ℝ) ^ (δ / 3) * K ^ (δ / 3) :=
          mul_le_mul (mul_le_mul h1Cτ h2ge1 zero_le_one hCτ.le) hKge1 zero_le_one (by positivity)
  have hsqrt2K : Real.sqrt (2 * K) ≤ 2 * K ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow K]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hK_pow3 : (K ^ (δ / 3)) ^ 3 = K ^ δ := by
    rw [← Real.rpow_mul_natCast hKpos.le]; congr 1; push_cast; ring
  have h2_pow3 : ((2 : ℝ) ^ (δ / 3)) ^ 3 = (2 : ℝ) ^ δ := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring
  have hK52 : K ^ 2 * K ^ ((1 : ℝ) / 2) = K ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_add hKpos]; congr 1; norm_num
  have hKQ_rpow : K ^ δ * Q ^ δ = (K * Q) ^ δ := (Real.mul_rpow hKpos.le hQpos.le).symm
  have hBtau_cubed : B_tau ^ 3 = Cτ ^ 3 * (2 : ℝ) ^ δ * K ^ δ := by
    dsimp only [B_tau]; rw [mul_pow, mul_pow, h2_pow3, hK_pow3]
  have hbracket :
      B_tau ^ 2 * (Q / K + B_tau * Real.sqrt (2 * K)) ≤
      2 * B_tau ^ 3 * (Q / K + K ^ ((1 : ℝ) / 2)) := by
    have h1 : B_tau ^ 2 * (Q / K) ≤ B_tau ^ 3 * (Q / K) := by
      have hle : B_tau ^ 2 ≤ B_tau ^ 3 := by nlinarith [hBtau_ge1]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 : B_tau ^ 2 * (B_tau * Real.sqrt (2 * K)) ≤ 2 * B_tau ^ 3 * K ^ ((1 : ℝ) / 2) := by
      calc B_tau ^ 2 * (B_tau * Real.sqrt (2 * K)) = B_tau ^ 3 * Real.sqrt (2 * K) := by ring
        _ ≤ B_tau ^ 3 * (2 * K ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsqrt2K (by positivity)
        _ = 2 * B_tau ^ 3 * K ^ ((1 : ℝ) / 2) := by ring
    have h3 : B_tau ^ 3 * (Q / K) ≤ 2 * B_tau ^ 3 * (Q / K) := by
      have hnn : 0 ≤ B_tau ^ 3 * (Q / K) := by positivity
      linarith
    calc B_tau ^ 2 * (Q / K + B_tau * Real.sqrt (2 * K))
        = B_tau ^ 2 * (Q / K) + B_tau ^ 2 * (B_tau * Real.sqrt (2 * K)) := by ring
      _ ≤ 2 * B_tau ^ 3 * (Q / K) + 2 * B_tau ^ 3 * K ^ ((1 : ℝ) / 2) := add_le_add (h1.trans h3) h2
      _ = 2 * B_tau ^ 3 * (Q / K + K ^ ((1 : ℝ) / 2)) := by ring
  calc M * ‖∑ k₁ ∈ Kset, (α k₁ : ℂ) * ∑ k₂ ∈ Kset, (α k₂ : ℂ) *
          ∑ d ∈ k₂.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ g_a ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g_a : ℂ) *
              ∑ e ∈ Eset, (((1 / (Nat.totient e : ℝ)) : ℝ) : ℂ) *
                innerHQ k₁ (Nat.lcm e (Nat.lcm d g_a))‖
      ≤ M * ((2 * K) * (2 * K) * B_tau * (a.natAbs : ℝ) * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) * B_hq) :=
        mul_le_mul_of_nonneg_left houter hM.le
    _ = (32 * Cw * Cφ * (3 : ℝ) ^ δ * Q ^ δ * (a.natAbs : ℝ) ^ 3 * (K ^ 2 / Q)) *
          (B_tau ^ 2 * (Q / K + B_tau * Real.sqrt (2 * K))) := by
        dsimp only [B_hq]; field_simp [hM.ne', hQpos.ne']; ring
    _ ≤ (32 * Cw * Cφ * (3 : ℝ) ^ δ * Q ^ δ * (a.natAbs : ℝ) ^ 3 * (K ^ 2 / Q)) *
          (2 * B_tau ^ 3 * (Q / K + K ^ ((1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = 64 * Cw * Cφ * Cτ ^ 3 * (3 : ℝ) ^ δ * (2 : ℝ) ^ δ *
          (a.natAbs : ℝ) ^ 3 * (K ^ δ * Q ^ δ) * (K + K ^ 2 * K ^ ((1 : ℝ) / 2) / Q) := by
        rw [hBtau_cubed]; field_simp [hKpos.ne', hQpos.ne']; ring
    _ = 64 * Cw * Cφ * Cτ ^ 3 * (3 : ℝ) ^ δ * (2 : ℝ) ^ δ *
          (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) := by
        rw [hKQ_rpow, hK52]
    _ ≤ C0 * (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) := by
        dsimp only [C0]
        have h64 : (64 : ℝ) ≤ 512 := by norm_num
        have hnn : 0 ≤ Cw * Cφ * Cτ ^ 3 * (3 : ℝ) ^ δ * (2 : ℝ) ^ δ *
            (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) := by positivity
        nlinarith

/-- Combined `|S₂ - M₀|` bound:
for every `δ > 0`, `∃ C > 0` such that whenever `a ≠ 0`, `1 ≤ Q`, `1 ≤ K`, `0 < M`,
`2 * |a| ≤ K * Q`, `⌈3 * Q⌉₊ ≤ R_Q`, `⌈3 * M⌉₊ ≤ R_M`, `∀ k ∈ Kset, K ≤ k ≤ 2 K ∧ |α k| ≤ 1`,
`|stage1S2 - stage1M0| ≤ C * (|a|^3 * (K * Q)^δ * (K + K^(5/2)/Q) + |a|^5 * Q / (K^3 * M^5))`. -/
theorem stage1_S2_sub_M0_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q R_M : ℕ} {Q K M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        a ≠ 0 → 1 ≤ Q → 1 ≤ K → 0 < M → 2 * (a.natAbs : ℝ) ≤ K * Q →
        ⌈3 * Q⌉₊ ≤ R_Q → ⌈3 * M⌉₊ ≤ R_M →
        (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        |stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| ≤
          C * ((a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) +
            (a.natAbs : ℝ) ^ 5 * Q / (K ^ 3 * M ^ 5)) := by
  obtain ⟨Ct, hCt, htail⟩ := stage1_S2_trunc_tail_bound
  obtain ⟨Co, hCo, hosc⟩ := stage1_S2_osc_bound hδ
  refine ⟨max Co (128 * Ct), by positivity, ?_⟩
  intro R_Q R_M Q K M Kset α a ha hQ1 hK1 hM h2a hRQ hRM hKsub
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  set H_max : ℕ := ⌊K * Q / (a.natAbs : ℝ)⌋₊
  have hH_ge2 : (2 : ℝ) ≤ K * Q / (a.natAbs : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
  have hH1 : 1 ≤ H_max := Nat.one_le_floor_iff _ |>.mpr (by linarith)
  have hH_le : (H_max : ℝ) ≤ K * Q / (a.natAbs : ℝ) := Nat.floor_le (by positivity)
  have hH_ge_half : K * Q / (2 * (a.natAbs : ℝ)) ≤ (H_max : ℝ) := by
    have hlt := Nat.lt_floor_add_one (K * Q / (a.natAbs : ℝ))
    have h1 : (K * Q / (a.natAbs : ℝ)) / 2 ≤ K * Q / (a.natAbs : ℝ) - 1 := by linarith
    calc K * Q / (2 * (a.natAbs : ℝ)) = (K * Q / (a.natAbs : ℝ)) / 2 := by ring
      _ ≤ (H_max : ℝ) := by linarith
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk => by
      have h1 : 1 ≤ k := by exact_mod_cast hK1.trans (hKsub k hk).1
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hreal_norm : |stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| =
      ‖((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_norm]
  have htri : ‖((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ)‖ ≤
      ‖((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ) -
          stage1S2TruncSum R_Q H_max Q M Kset α a‖ +
      ‖stage1S2TruncSum R_Q H_max Q M Kset α a‖ := by
    have := norm_add_le
      (((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ) -
        stage1S2TruncSum R_Q H_max Q M Kset α a)
      (stage1S2TruncSum R_Q H_max Q M Kset α a)
    simpa [sub_add_cancel] using this
  have ht := htail (R_Q := R_Q) (a := a) hQ1 hM hH1 hRM (fun k hk => (hKsub k hk).2.2)
  have ho := hosc ha hQ1 hK1 hM hRQ hH_le hKsub
  have ht_clean : Ct * (Kset.card : ℝ) ^ 2 * Q ^ 6 / (M ^ 5 * (H_max : ℝ) ^ 5) ≤
      (128 * Ct) * ((a.natAbs : ℝ) ^ 5 * Q / (K ^ 3 * M ^ 5)) := by
    have hH5 : (K * Q / (2 * (a.natAbs : ℝ))) ^ 5 ≤ (H_max : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hH_ge_half 5
    have hK2 : (Kset.card : ℝ) ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKcard 2
    calc Ct * (Kset.card : ℝ) ^ 2 * Q ^ 6 / (M ^ 5 * (H_max : ℝ) ^ 5)
        ≤ Ct * (2 * K) ^ 2 * Q ^ 6 / (M ^ 5 * (K * Q / (2 * (a.natAbs : ℝ))) ^ 5) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 hCt.le) (by positivity))
            (by positivity) (mul_le_mul_of_nonneg_left hH5 (by positivity))
      _ = (128 * Ct) * ((a.natAbs : ℝ) ^ 5 * Q / (K ^ 3 * M ^ 5)) := by
          field_simp [hKpos.ne', hQpos.ne', hM.ne', ha_pos.ne']; ring
  have h1 : ‖stage1S2TruncSum R_Q H_max Q M Kset α a‖ ≤
      max Co (128 * Ct) * ((a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q)) := by
    refine ho.trans ?_
    have hle : Co ≤ max Co (128 * Ct) := le_max_left _ _
    have hnn : 0 ≤ (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) := by positivity
    calc Co * (a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q)
        = Co * ((a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q)) := by ring
      _ ≤ max Co (128 * Ct) * ((a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q)) :=
          mul_le_mul_of_nonneg_right hle hnn
  have h2 : ‖((stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a : ℝ) : ℂ) -
        stage1S2TruncSum R_Q H_max Q M Kset α a‖ ≤
      max Co (128 * Ct) * ((a.natAbs : ℝ) ^ 5 * Q / (K ^ 3 * M ^ 5)) :=
    (ht.trans ht_clean).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact htri.trans ((add_le_add h2 h1).trans (le_of_eq (by ring)))

end
end MaynardPascadi.Part2Stage1B

