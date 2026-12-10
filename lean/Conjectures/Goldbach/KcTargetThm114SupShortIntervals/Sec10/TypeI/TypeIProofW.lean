import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Fork.TypeIMainF
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Fork.BrunGrhF

/-! Block (c) (owner KTc3): the per-multiplier, per-weight Type I estimate (Steps 1-3 of
Proposition 8.3) with two cutoffs `U`, `W` and a general antitone weight on the primes `q`.
Adapted from `KcSatheTarget.tiPerM_proof` (origin/main, `KcOmegaSatheTarget/TypeI.lean`). -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical
open KcSatheTarget KcSatheTarget.TypeIFinal

/-- The two-cutoff Type I kernel `w(v)`. -/
noncomputable def wUV (U W v : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 U, if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ)
      else 0) -
  ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
    if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l else 0

/-- The pointwise prime-in-progressions input (with monotone weights). -/
def GrhAP (Cg : ℝ) : Prop :=
  ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) →
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      Cg * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2

theorem grhAP_exists : ∃ Cg : ℝ, 0 < Cg ∧ GrhAP Cg := grh_primes_ap

/-- Data of one application (one `N`, one multiplier `a`, one range of primes). -/
structure PerData (ζ Cg δ ε0 : ℝ) (N a Y1 Y2 U W R0 : ℕ) : Prop where
  hCg : 0 < Cg
  hgrh : GrhAP Cg
  hN4 : 4 ≤ N
  hz4 : 4 * Real.log (N : ℝ) ≤ zcut ζ N
  hL1 : 1 ≤ Real.log (N : ℝ)
  hε0 : 0 ≤ ε0
  hbt_sum : (∑ f ∈ (Brun.Pz (zcut ζ N)).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
      (1 : ℝ) / (Nat.totient f : ℝ)) ≤ ε0
  hbt_card : (((Brun.Pz (zcut ζ N)).divisors.filter
      (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) ≤ (N : ℝ) ^ δ
  hbt_f : ∀ f ∈ (Brun.Pz (zcut ζ N)).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      (f : ℝ) ≤ (N : ℝ) ^ δ
  ha : 1 ≤ a
  hcop : Nat.Coprime a N
  hY1 : 1 ≤ Y1
  hY2N : Y2 ≤ N
  hW1 : 1 ≤ W
  hUWN : U * W ≤ N
  hWN : W ≤ N
  hq : ∀ q, Y1 < q → q ≤ Y2 → a * q < N ∧ ((U * W : ℕ) : ℝ) * (N : ℝ) ^ δ < (q : ℝ)

section
variable {ζ Cg δ ε0 : ℝ} {N a Y1 Y2 U W R0 : ℕ}

lemma PerData.U_le_UW (_P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) : U ≤ U * W :=
  Nat.le_mul_of_pos_right U _P.hW1

lemma PerData.W_le_UW (P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) (hU : 1 ≤ U) : W ≤ U * W :=
  Nat.le_mul_of_pos_left W hU

lemma PerData.inv_phi (P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) (t : ℕ) (ht1 : 1 ≤ t)
    (htN : t ≤ N) (hr : ∀ p ∈ t.primeFactors, zcut ζ N < (p : ℝ)) :
    (1 : ℝ) / (Nat.totient t : ℝ) ≤ 2 / (t : ℝ) := by
  have hNpos : (0 : ℝ) < N := by have := P.hN4; positivity
  have hω : (t.primeFactors.card : ℝ) ≤ zcut ζ N / 2 := by
    have h1 := card_primeFactors_le_log t (by omega)
    have h2 : Real.log (t : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast htN)
    linarith [P.hz4]
  have h2φ := le_two_mul_totient (zcut ζ N) (by linarith [P.hz4, P.hL1]) t (by omega) hr hω
  have hφpos : (0 : ℝ) < Nat.totient t := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
  rw [div_le_div_iff₀ hφpos (by positivity)]; linarith

lemma PerData.card_Q_le (_P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) :
    (((Finset.Ioc Y1 Y2).filter Nat.Prime).card : ℝ) ≤ (Y2 : ℝ) := by
  have h1 : ((Finset.Ioc Y1 Y2).filter Nat.Prime).card ≤ Y2 :=
    calc ((Finset.Ioc Y1 Y2).filter Nat.Prime).card ≤ (Finset.Ioc Y1 Y2).card :=
          Finset.card_filter_le _ _
      _ = Y2 - Y1 := Nat.card_Ioc Y1 Y2
      _ ≤ Y2 := Nat.sub_le Y2 Y1
  exact_mod_cast h1

/-- One modulus `t ≤ U W`, coefficient `c` (vanishing unless `t` is `z`-rough). -/
lemma PerData.one_term (P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0) (t : ℕ) (ht1 : 1 ≤ t)
    (htUW : t ≤ U * W) (c K : ℝ) (hK : 0 ≤ K) (hc : |c| ≤ K)
    (hcr : c ≠ 0 → ∀ p ∈ t.primeFactors, zcut ζ N < (p : ℝ))
    (Wt : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hWt : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ Wt n ∧ Wt n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → Wt (n + 1) ≤ Wt n) :
    |c * (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
          if t ∣ N - a * q then Rr (zcut ζ N) (N - a * q) * Wt q else 0) -
      c * ((if Nat.Coprime t (a * N) then (1 / (Nat.totient t : ℝ)) else 0) * Vz ζ N a *
          ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, Wt q)| ≤
      K * ((4 / (t : ℝ)) * ε0 * (B * (Y2 : ℝ)) +
        (N : ℝ) ^ δ * (Cg * B * Real.sqrt (Y2 : ℝ) * (3 * Real.log (N : ℝ)) ^ 2)) := by
  set L := Real.log (N : ℝ) with hLdef
  set z := zcut ζ N with hzdef
  have hN4 := P.hN4
  have hNpos : (0 : ℝ) < N := by positivity
  have hL0 : 0 < L := by linarith [P.hL1]
  have hRHS0 : 0 ≤ (4 / (t : ℝ)) * ε0 * (B * (Y2 : ℝ)) +
      (N : ℝ) ^ δ * (Cg * B * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) := by
    have := P.hε0; have := P.hCg; positivity
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
  have hr := hcr hc0
  by_cases hY : Y1 < Y2
  swap
  · rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty,
      Finset.sum_empty, mul_zero, mul_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hK hRHS0
  have hz1 : 1 ≤ z := by linarith [P.hz4, P.hL1]
  have htN : t ≤ N := le_trans htUW P.hUWN
  have hlog3L : ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ≤ 3 * L := by
    intro f hf
    have hfle : (f : ℝ) ≤ (N : ℝ) ^ δ := P.hbt_f f hf
    have htf_le_N : ((t * f : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hq2 := (P.hq Y2 hY le_rfl).2
      have h1 : ((t * f : ℕ) : ℝ) ≤ ((U * W : ℕ) : ℝ) * (N : ℝ) ^ δ := by
        push_cast
        exact mul_le_mul (by exact_mod_cast htUW) hfle (Nat.cast_nonneg _) (by positivity)
      have h2 : (Y2 : ℝ) ≤ N := by exact_mod_cast P.hY2N
      linarith
    have hY2_2 : (Y2 : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have : (Y2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast P.hY2N
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have hprod_le : 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2) ≤ (N : ℝ) ^ 3 := by
      have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      calc 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)
          ≤ 2 * (N : ℝ) * (2 * (N : ℝ)) := by
            apply mul_le_mul _ hY2_2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left htf_le_N (by norm_num)
        _ = 4 * (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4N (by positivity)
        _ = (N : ℝ) ^ 3 := by ring
    by_cases htf0 : t * f = 0
    · rw [htf0]; simp; positivity
    · have h1 := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow] at h1; simpa using h1
  have hmq : ∀ q, Y1 < q → q ≤ Y2 → a * q < N ∧ (t : ℝ) * (N : ℝ) ^ δ < (q : ℝ) := by
    intro q h1 h2
    obtain ⟨hq1, hq2⟩ := P.hq q h1 h2
    refine ⟨hq1, lt_of_le_of_lt ?_ hq2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast htUW) (by positivity)
  have h1 := one_mod_brun_grh Cg P.hCg P.hgrh N a Y1 Y2 t R0 z ((N : ℝ) ^ δ) (3 * L)
    hz1 ht1 P.hcop P.hY1 (by positivity) hr P.hbt_f hmq hlog3L Wt B hB hWt hWm
  have hV : (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N),
      (1 - 1 / ((p : ℝ) - 1))) = Vz ζ N a := rfl
  rw [hV] at h1
  set Q := (Finset.Ioc Y1 Y2).filter Nat.Prime with hQ
  have hWsum0 : 0 ≤ ∑ q ∈ Q, Wt q := by
    apply Finset.sum_nonneg; intro q hq
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    exact (hWt q hq'.1 hq'.2).1
  have hWsum : ∑ q ∈ Q, Wt q ≤ B * (Y2 : ℝ) := by
    calc ∑ q ∈ Q, Wt q ≤ ∑ _q ∈ Q, B := Finset.sum_le_sum fun q hq => by
            have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
            exact (hWt q hq'.1 hq'.2).2
      _ = (Q.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y2 : ℝ) * B := mul_le_mul_of_nonneg_right P.card_Q_le hB
      _ = B * (Y2 : ℝ) := by ring
  have h3 : (2 / (Nat.totient t : ℝ)) ≤ 4 / (t : ℝ) := by
    have h := P.inv_phi t ht1 htN hr
    calc 2 / (Nat.totient t : ℝ) = 2 * (1 / (Nat.totient t : ℝ)) := by ring
      _ ≤ 2 * (2 / (t : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 / (t : ℝ) := by ring
  have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
      (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have ha : (2 / (Nat.totient t : ℝ)) *
        (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
          (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ q ∈ Q, Wt q) ≤
      (4 / (t : ℝ)) * ε0 * (B * (Y2 : ℝ)) := by
    have := P.hε0
    apply mul_le_mul _ hWsum hWsum0 (by positivity)
    exact mul_le_mul h3 P.hbt_sum hsum_nn (by positivity)
  have hb : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
        (Cg * B * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤
      (N : ℝ) ^ δ * (Cg * B * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) := by
    have := P.hCg
    exact mul_le_mul_of_nonneg_right P.hbt_card (by positivity)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hc (le_trans h1 (add_le_add ha hb)) (abs_nonneg _) hK

/-- Pointwise decomposition of `w · R_z(v) w(v)`. -/
lemma point_decomp (ζ : ℝ) (N U W v : ℕ) (hv : 1 ≤ v) (w : ℝ) :
    w * (Rr (zcut ζ N) v * wUV U W v) =
      (∑ d ∈ Icc 1 U, nuz ζ N d *
        (if d ∣ v then Rr (zcut ζ N) v * (w * Real.log (v : ℝ)) else 0)) -
      (∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
        (if d ∣ v then Rr (zcut ζ N) v * w else 0)) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) * (if d * l ∣ v then Rr (zcut ζ N) v * w else 0)) := by
  set z := zcut ζ N
  unfold wUV
  rw [mul_sub, mul_sub]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    by_cases hdv : d ∣ v
    · simp only [hdv, ite_true]
      have hlog : Real.log ((v / d : ℕ) : ℝ) = Real.log (v : ℝ) - Real.log (d : ℝ) := by
        have hq0 : v / d ≠ 0 := by
          intro h0
          rcases Nat.div_eq_zero_iff.mp h0 with h | h
          · omega
          · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
        have hmul : (((v / d : ℕ) : ℝ)) * (d : ℝ) = (v : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdv
        have hlogm := Real.log_mul (by exact_mod_cast hq0 : (((v / d : ℕ) : ℝ)) ≠ 0)
          (by exact_mod_cast (show d ≠ 0 by omega) : (d : ℝ) ≠ 0)
        rw [hmul] at hlogm; linarith
      have hR_eq : Rr z v = Rr z d * Rr z v := by
        by_cases hr : ∀ p ∈ v.primeFactors, z < (p : ℝ)
        · have hrd : ∀ p ∈ d.primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrd h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      rw [hlog, TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
      calc w * (Rr z v * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log (v : ℝ) - Real.log (d : ℝ))))
          = w * ((Rr z d * Rr z v) * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log (v : ℝ) - Real.log (d : ℝ)))) := by rw [← hR_eq]
        _ = Rr z d * (ArithmeticFunction.moebius d : ℝ) * (Rr z v * (w * Real.log (v : ℝ))) -
            Rr z d * (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) * (Rr z v * w) := by
          ring
    · simp [hdv]
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    by_cases hdv : d * l ∣ v
    · simp only [hdv, ite_true]
      have hR_eq : Rr z v = Rr z (d * l) * Rr z v := by
        by_cases hr : ∀ p ∈ v.primeFactors, z < (p : ℝ)
        · have hrdl : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrdl h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      calc w * (Rr z v * ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l))
          = w * ((Rr z (d * l) * Rr z v) *
              ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)) := by
            rw [← hR_eq]
        _ = (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr z (d * l) * (Rr z v * w) := by ring
    · simp [hdv]

/-- Pointwise form of the main term. -/
lemma point_main (ζ : ℝ) (N a U W : ℕ) (w y : ℝ) :
    w * (Vz ζ N a * DmUV ζ N a U W y) =
      (∑ d ∈ Icc 1 U, nuz ζ N d *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a * (w * y))) -
      (∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a * w)) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) *
        ((if Nat.Coprime (d * l) (a * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) *
          Vz ζ N a * w)) := by
  unfold DmUV feT
  rw [mul_sub, mul_sub]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d _
    split_ifs <;> ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    split_ifs <;> ring

/-- Decomposition summed over `q`. -/
lemma sum_decomp (ζ : ℝ) (N a U W : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ N - a * q)
    (Wt : ℕ → ℝ) :
    ∑ q ∈ Q, Wt q * (Rr (zcut ζ N) (N - a * q) * wUV U W (N - a * q)) =
      (∑ d ∈ Icc 1 U, nuz ζ N d * ∑ q ∈ Q,
        (if d ∣ N - a * q then Rr (zcut ζ N) (N - a * q) *
          (Wt q * Real.log ((N - a * q : ℕ) : ℝ)) else 0)) -
      (∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) * ∑ q ∈ Q,
        (if d ∣ N - a * q then Rr (zcut ζ N) (N - a * q) * Wt q else 0)) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) * ∑ q ∈ Q,
        (if d * l ∣ N - a * q then Rr (zcut ζ N) (N - a * q) * Wt q else 0)) := by
  rw [Finset.sum_congr rfl (fun q hq => point_decomp ζ N U W (N - a * q) (hQ q hq) (Wt q))]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm

/-- Main term summed over `q`. -/
lemma sum_main (ζ : ℝ) (N a U W : ℕ) (Q : Finset ℕ) (Wt : ℕ → ℝ) :
    ∑ q ∈ Q, Wt q * (Vz ζ N a * DmUV ζ N a U W (Real.log ((N - a * q : ℕ) : ℝ))) =
      (∑ d ∈ Icc 1 U, nuz ζ N d *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a *
          ∑ q ∈ Q, Wt q * Real.log ((N - a * q : ℕ) : ℝ))) -
      (∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a *
          ∑ q ∈ Q, Wt q)) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) *
        ((if Nat.Coprime (d * l) (a * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) *
          Vz ζ N a * ∑ q ∈ Q, Wt q)) := by
  rw [Finset.sum_congr rfl (fun q _ => point_main ζ N a U W (Wt q)
    (Real.log ((N - a * q : ℕ) : ℝ)))]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]

lemma harm_le (N U : ℕ) (hUN : U ≤ N) (hL1 : 1 ≤ Real.log (N : ℝ)) :
    ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 := KcSatheTarget.sum_inv_Icc_le U
  have h2 : Real.log (U : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hU0 : U = 0
    · rw [hU0]; simp; linarith
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hUN)
  linarith

lemma rough_of_Rr_ne {z : ℝ} {t : ℕ} (h : Rr z t ≠ 0) : ∀ p ∈ t.primeFactors, z < (p : ℝ) := by
  by_contra hc
  exact h (by unfold Rr; exact ite_eq_right_iff.mpr (fun h' => absurd h' hc))

lemma abs_Rr_le (z : ℝ) (t : ℕ) : |Rr z t| ≤ 1 := by
  unfold Rr; split_ifs <;> simp

set_option maxHeartbeats 1600000 in
/-- Steps 1-3 for one multiplier and one antitone weight. -/
theorem PerData.perW (P : PerData ζ Cg δ ε0 N a Y1 Y2 U W R0)
    (Wt : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hWt : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ Wt n ∧ Wt n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → Wt (n + 1) ≤ Wt n) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
        Wt q * (Rr (zcut ζ N) (N - a * q) * wUV U W (N - a * q))) -
      ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
        Wt q * (Vz ζ N a * DmUV ζ N a U W (Real.log ((N - a * q : ℕ) : ℝ)))| ≤
      B * (32 * ε0 * Real.log (N : ℝ) ^ 3 * (Y2 : ℝ) +
        27 * Cg * Real.log (N : ℝ) ^ 3 * (N : ℝ) ^ δ * ((U * W : ℕ) : ℝ) *
          Real.sqrt (Y2 : ℝ)) := by
  set L := Real.log (N : ℝ) with hLdef
  set z := zcut ζ N with hzdef
  set Q := (Finset.Ioc Y1 Y2).filter Nat.Prime with hQdef
  have hN4 := P.hN4
  have hNpos : (0 : ℝ) < N := by positivity
  have hL1 := P.hL1
  have hL0 : 0 < L := by linarith
  have hε0 := P.hε0
  have hCg := P.hCg
  have hUN : U ≤ N := le_trans P.U_le_UW P.hUWN
  have hWN := P.hWN
  have hQv : ∀ q ∈ Q, 1 ≤ N - a * q := by
    intro q hq
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have := (P.hq q hq'.1 hq'.2).1; omega
  rw [sum_decomp ζ N a U W Q hQv Wt, sum_main ζ N a U W Q Wt]
  have hWl_b : ∀ n, Y1 < n → n ≤ Y2 →
      0 ≤ (fun q => Wt q * Real.log ((N - a * q : ℕ) : ℝ)) n ∧
        (fun q => Wt q * Real.log ((N - a * q : ℕ) : ℝ)) n ≤ B * L := by
    intro n h1 h2
    have hv1 : 1 ≤ N - a * n := by have := (P.hq n h1 h2).1; omega
    have hl0 : 0 ≤ Real.log ((N - a * n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hv1)
    have hlL : Real.log ((N - a * n : ℕ) : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast Nat.sub_le N (a * n))
    obtain ⟨w0, wB⟩ := hWt n h1 h2
    exact ⟨mul_nonneg w0 hl0, mul_le_mul wB hlL hl0 hB⟩
  have hWl_m : ∀ n, Y1 < n → n < Y2 →
      (fun q => Wt q * Real.log ((N - a * q : ℕ) : ℝ)) (n + 1) ≤
        (fun q => Wt q * Real.log ((N - a * q : ℕ) : ℝ)) n := by
    intro n h1 h2
    have hv1 : 1 ≤ N - a * (n + 1) := by
      have := (P.hq (n + 1) (by omega) (by omega)).1; omega
    have hl0 : 0 ≤ Real.log ((N - a * (n + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hv1)
    have hmono : Real.log ((N - a * (n + 1) : ℕ) : ℝ) ≤ Real.log ((N - a * n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hv1)
        (by exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_left a (by omega)) N)
    exact mul_le_mul (hWm n h1 h2) hmono hl0 (hWt n h1 (by omega)).1
  have hnuz : ∀ d, 1 ≤ d → |nuz ζ N d| ≤ 1 ∧
      (nuz ζ N d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ)) := by
    intro d hd1
    rw [TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
    refine ⟨?_, fun h => rough_of_Rr_ne (left_ne_zero_of_mul h)⟩
    rw [abs_mul]
    exact le_trans (mul_le_mul (abs_Rr_le _ _) (TIM.abs_moebius_le_one d) (abs_nonneg _)
      zero_le_one) (by rw [one_mul])
  set G : ℝ := (N : ℝ) ^ δ * (Cg * B * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  -- Error 1
  have hE1 : |(∑ d ∈ Icc 1 U, nuz ζ N d * ∑ q ∈ Q,
        (if d ∣ N - a * q then Rr z (N - a * q) *
          (Wt q * Real.log ((N - a * q : ℕ) : ℝ)) else 0)) -
      (∑ d ∈ Icc 1 U, nuz ζ N d *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a *
          ∑ q ∈ Q, Wt q * Real.log ((N - a * q : ℕ) : ℝ)))| ≤
      ∑ d ∈ Icc 1 U, ((4 / (d : ℝ)) * ε0 * ((B * L) * (Y2 : ℝ)) + L * G) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
    obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
    have h := P.one_term d hd1 (le_trans hdU P.U_le_UW) (nuz ζ N d) 1 zero_le_one
      (hnuz d hd1).1 (hnuz d hd1).2
      (fun q => Wt q * Real.log ((N - a * q : ℕ) : ℝ)) (B * L) (by positivity) hWl_b hWl_m
    rw [one_mul] at h
    refine le_trans h (le_of_eq ?_)
    rw [hG]; ring
  -- Error 2
  have hE2 : |(∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) * ∑ q ∈ Q,
        (if d ∣ N - a * q then Rr z (N - a * q) * Wt q else 0)) -
      (∑ d ∈ Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (a * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N a *
          ∑ q ∈ Q, Wt q))| ≤
      ∑ d ∈ Icc 1 U, L * ((4 / (d : ℝ)) * ε0 * (B * (Y2 : ℝ)) + G) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
    obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have hlogdL : Real.log (d : ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_trans hdU hUN)
    have hc : |nuz ζ N d * Real.log (d : ℝ)| ≤ L := by
      rw [abs_mul, abs_of_nonneg hlogd0]
      exact le_trans (mul_le_mul (hnuz d hd1).1 hlogdL hlogd0 zero_le_one) (by rw [one_mul])
    exact P.one_term d hd1 (le_trans hdU P.U_le_UW) _ L hL0.le hc
      (fun h => (hnuz d hd1).2 (left_ne_zero_of_mul h)) Wt B hB hWt hWm
  -- Error 3
  have hE3 : |(∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr z (d * l)) * ∑ q ∈ Q,
        (if d * l ∣ N - a * q then Rr z (N - a * q) * Wt q else 0)) -
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr z (d * l)) *
        ((if Nat.Coprime (d * l) (a * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) *
          Vz ζ N a * ∑ q ∈ Q, Wt q))| ≤
      ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        L * ((4 / ((d * l : ℕ) : ℝ)) * ε0 * (B * (Y2 : ℝ)) + G) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
    obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l hl => ?_)
    obtain ⟨hl1, hlW⟩ := Finset.mem_Icc.mp hl
    have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
    have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
      le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlW hWN))
    have hc : |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr z (d * l)| ≤ L := by
      rw [abs_mul, abs_mul, abs_of_nonneg hΛ0]
      have h1 := TIM.abs_moebius_le_one d
      have h2 := abs_Rr_le z (d * l)
      calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
            |Rr z (d * l)| ≤ 1 * L * 1 := by gcongr
        _ = L := by ring
    exact P.one_term (d * l) hdl1 (Nat.mul_le_mul hdU hlW) _ L hL0.le hc
      (fun h => rough_of_Rr_ne (right_ne_zero_of_mul h)) Wt B hB hWt hWm
  -- harmonic sums
  have hH1 := harm_le N U hUN hL1
  have hH2 := harm_le N W hWN hL1
  set H1 := ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) with hH1def
  set H2 := ∑ d ∈ Finset.Icc 1 W, (1 : ℝ) / (d : ℝ) with hH2def
  have hH1n : 0 ≤ H1 := Finset.sum_nonneg fun _ _ => by positivity
  have hH2n : 0 ≤ H2 := Finset.sum_nonneg fun _ _ => by positivity
  have hS1 : ∑ d ∈ Icc 1 U, ((4 / (d : ℝ)) * ε0 * ((B * L) * (Y2 : ℝ)) + L * G) =
      4 * ε0 * (B * L * (Y2 : ℝ)) * H1 + (U : ℝ) * (L * G) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, hH1def, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro d _; ring
  have hS2 : ∑ d ∈ Icc 1 U, L * ((4 / (d : ℝ)) * ε0 * (B * (Y2 : ℝ)) + G) =
      L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 + (U : ℝ) * G) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, hH1def, Finset.mul_sum]
    congr 2; apply Finset.sum_congr rfl; intro d _; ring
  have hS3 : ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        L * ((4 / ((d * l : ℕ) : ℝ)) * ε0 * (B * (Y2 : ℝ)) + G) =
      L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2 + (U : ℝ) * (W : ℝ) * G) := by
    have hin : ∀ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W,
        L * ((4 / ((d * l : ℕ) : ℝ)) * ε0 * (B * (Y2 : ℝ)) + G) =
        L * (4 * ε0 * (B * (Y2 : ℝ)) * (1 / (d : ℝ)) * H2 + (W : ℝ) * G) := by
      intro d _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, hH2def, Finset.mul_sum]
      congr 2; apply Finset.sum_congr rfl; intro l _; push_cast; ring
    rw [Finset.sum_congr rfl hin, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hc : ∑ d ∈ Icc 1 U, 4 * ε0 * (B * (Y2 : ℝ)) * (1 / (d : ℝ)) * H2 =
        4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hc]; ring
  rw [hS1] at hE1; rw [hS2] at hE2; rw [hS3] at hE3
  have htri : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      |(a1 - a2 - a3) - (b1 - b2 - b3)| ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| := by
    intro a1 a2 a3 b1 b2 b3
    have heq : (a1 - a2 - a3) - (b1 - b2 - b3) = (a1 - b1) - (a2 - b2) - (a3 - b3) := by ring
    rw [heq]
    calc |(a1 - b1) - (a2 - b2) - (a3 - b3)| ≤ |(a1 - b1) - (a2 - b2)| + |a3 - b3| :=
          abs_sub _ _
      _ ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| := by linarith [abs_sub (a1 - b1) (a2 - b2)]
  refine le_trans (htri _ _ _ _ _ _) ?_
  -- numerics
  set X := ε0 * B * (Y2 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hUW : (U : ℝ) ≤ ((U * W : ℕ) : ℝ) := by exact_mod_cast P.U_le_UW
  have hUW' : ((U * W : ℕ) : ℝ) = (U : ℝ) * (W : ℝ) := by push_cast; ring
  have hLG0 : 0 ≤ L * G := by positivity
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have k1 : 4 * ε0 * (B * L * (Y2 : ℝ)) * H1 ≤ 8 * X * L ^ 3 := by
    have : 4 * ε0 * (B * L * (Y2 : ℝ)) * H1 = (4 * X * L) * H1 := by rw [hX]; ring
    rw [this]
    calc (4 * X * L) * H1 ≤ (4 * X * L) * (2 * L) := mul_le_mul_of_nonneg_left hH1 (by positivity)
      _ = 8 * X * L ^ 2 := by ring
      _ ≤ 8 * X * L ^ 3 := mul_le_mul_of_nonneg_left hL23 (by positivity)
  have k2 : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1) ≤ 8 * X * L ^ 3 := by
    have : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1) = (4 * X * L) * H1 := by rw [hX]; ring
    rw [this]
    calc (4 * X * L) * H1 ≤ (4 * X * L) * (2 * L) := mul_le_mul_of_nonneg_left hH1 (by positivity)
      _ = 8 * X * L ^ 2 := by ring
      _ ≤ 8 * X * L ^ 3 := mul_le_mul_of_nonneg_left hL23 (by positivity)
  have k3 : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2) ≤ 16 * X * L ^ 3 := by
    have : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2) = (4 * X * L) * (H1 * H2) := by rw [hX]; ring
    rw [this]
    calc (4 * X * L) * (H1 * H2) ≤ (4 * X * L) * ((2 * L) * (2 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hH1 hH2 hH2n (by positivity)) (by positivity)
      _ = 16 * X * L ^ 3 := by ring
  have k4 : (U : ℝ) * (L * G) ≤ ((U * W : ℕ) : ℝ) * (L * G) := mul_le_mul_of_nonneg_right hUW hLG0
  have k5 : L * ((U : ℝ) * G) ≤ ((U * W : ℕ) : ℝ) * (L * G) := by
    have := mul_le_mul_of_nonneg_right hUW hLG0; linarith [this]
  have k6 : L * ((U : ℝ) * (W : ℝ) * G) = ((U * W : ℕ) : ℝ) * (L * G) := by rw [hUW']; ring
  have hfin : ((U * W : ℕ) : ℝ) * (L * G) * 3 = B * (27 * Cg * L ^ 3 * (N : ℝ) ^ δ *
      ((U * W : ℕ) : ℝ) * Real.sqrt (Y2 : ℝ)) := by rw [hG]; ring
  have hfin2 : 32 * X * L ^ 3 = B * (32 * ε0 * L ^ 3 * (Y2 : ℝ)) := by rw [hX]; ring
  have e2 : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 + (U : ℝ) * G) =
      L * (4 * ε0 * (B * (Y2 : ℝ)) * H1) + L * ((U : ℝ) * G) := by ring
  have e3 : L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2 + (U : ℝ) * (W : ℝ) * G) =
      L * (4 * ε0 * (B * (Y2 : ℝ)) * H1 * H2) + L * ((U : ℝ) * (W : ℝ) * G) := by ring
  rw [e2] at hE2; rw [e3] at hE3
  rw [mul_add, ← hfin2]
  linarith

end

end KcSec10.TypeI
