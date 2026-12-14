import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTETwo
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTEOneSmooth
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispBulkErrors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

section PsLibTDispScalesScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Filter

namespace TwinSwitch.Disp

noncomputable def truncationOne (Y : ℝ) (M Q R S : ℕ) : ℕ :=
  ⌊Y * Q * ((R * S : ℕ) : ℝ) / M⌋₊

noncomputable def truncationTwo (Y : ℝ) (M Q R S : ℕ) : ℕ :=
  ⌊Y * Q * ((R * S : ℕ) : ℝ)^2 / M⌋₊

structure ScaleBounds (x margin Y : ℝ) (M N Q R S : ℕ) : Prop where
  eTwo : ETwo.Ranges x Y (x^(margin/8)) M N Q R S (truncationTwo Y M Q R S)
  q_lt : 3 * Q < N
  rs_lt : 4 * (R * S) < N
  hOne_lt : 4 * truncationOne Y M Q R S < N
  poissonOne : 12 * (Q : ℝ) * ((R * S : ℕ) : ℝ) /
    (((truncationOne Y M Q R S : ℝ) + 1) * M) ≤ 12 / Y
  poissonTwo : 48 * (Q : ℝ) * ((R * S : ℕ) : ℝ)^2 /
    (((truncationTwo Y M Q R S : ℝ) + 1) * M) ≤ 48 / Y
  eOne : (R : ℝ) * S * (N : ℝ)^(3/2 : ℝ) ≤ x^(1-1/20 : ℝ)
  saving : x^(1/10^10 : ℝ) * Real.sqrt (Y / x^(margin/8)) ≤ x^(-(margin/40))

private lemma power_budget {x a b C : ℝ} (hx : 1 ≤ x)
    (hlarge : 2000000 ≤ x^(1/10^9 : ℝ)) (hC : C < 2000000)
    (hab : a + 1/10^9 ≤ b) : C * x^a < x^b := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    C * x^a < x^(1/10^9 : ℝ) * x^a :=
      mul_lt_mul_of_pos_right (hC.trans_le hlarge) (Real.rpow_pos_of_pos hx0 _)
    _ = x^(a + 1/10^9 : ℝ) := by rw [Real.rpow_add hx0, mul_comm]
    _ ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx hab

private lemma floor_ratio {Y M U C : ℝ} (hY : 0 < Y) (hM : 0 < M) (hC : 0 ≤ C) :
    C * U / (((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1) / M ≤ C / Y := by
  have hF : (0 : ℝ) < ((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1 := by positivity
  have h := (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one (Y * U / M))
  rw [div_le_iff₀ hM, div_le_iff₀ hF, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hY]
  calc
    C * U * Y = C * (Y * U) := by ring
    _ ≤ C * ((((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1) * M) := mul_le_mul_of_nonneg_left h.le hC
    _ = _ := by ring

theorem truncation_saving {x margin Y : ℝ} (hx : 1 ≤ x)
    (hmargin : (1/10^8 : ℝ) ≤ margin) (hY : Y ≤ x^(margin/100)) :
    x^(1/10^10 : ℝ) * Real.sqrt (Y / x^(margin/8)) ≤ x^(-(margin/40)) := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ x^(1/10^10 : ℝ) * Real.sqrt (x^(margin/100) / x^(margin/8)) := by gcongr
    _ = x^(1/10^10+(margin/100-margin/8)*(1/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0, ← Real.rpow_mul hx0.le,
        ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hmargin])

set_option maxHeartbeats 2500000 in
/-- One logarithmic or small-power truncation is admissible in both frequency estimates. -/
theorem scales_of_large {x margin t q r s Y : ℝ} {M N Q R S : ℕ}
    (hx : 1 ≤ x) (hlarge : 2000000 ≤ x^(1/10^9 : ℝ))
    (hmargin : (1/10^8 : ℝ) ≤ margin) (htl : 9/20 ≤ t) (htu : t ≤ 49/100)
    (shape : Sieve.AnalyticShape margin t q r s)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (hNlo : x^t/2 ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ 2*x^t)
    (hNMlo : x/3 ≤ (N : ℝ)*M)
    (hQ : (Q : ℝ) ≤ 2*x^q) (hR : (R : ℝ) ≤ 2*x^r) (hS : (S : ℝ) ≤ 2*x^s)
    (hY : 1 ≤ Y) (hYhi : Y ≤ x^(margin/100)) :
    ScaleBounds x margin Y M N Q R S := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hm0 : 0 < (M : ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast hn
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hmargin0 : 0 < margin := by linarith
  have hshort := shape.short
  have hthird := shape.third
  have hspec8 := shape.firstSpectral
  have hspec5 := shape.secondSpectral
  have hrs_exp : r + s ≤ 1/2 - 3*t/5 := by
    linarith [shape.q_nonneg]
  let T : ℝ := ↑(R * S : ℕ)
  have hT : T ≤ 4*x^(r+s) := by
    calc
      T = (R : ℝ)*S := by exact Nat.cast_mul R S
      _ ≤ (2*x^r)*(2*x^s) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0]; ring
  have hT2 : T^2 ≤ 16*x^(2*(r+s)) := by
    calc
      T^2 ≤ (4*x^(r+s))^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        ring_nf
  have hN2 : (N : ℝ)^2 ≤ 4*x^(2*t) := by
    calc
      (N : ℝ)^2 ≤ (2*x^t)^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        ring_nf
  have hYQ : Y*(Q : ℝ) ≤ 2*x^(margin/100+q) := by
    calc
      Y*(Q : ℝ) ≤ x^(margin/100)*(2*x^q) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0]; ring
  have hXM : x ≤ 3*((N : ℝ)*M) := by linarith only [hNMlo]
  have hXM2 : x^2 ≤ 9*((N : ℝ)*M)^2 := by
    calc
      x^2 ≤ (3*((N : ℝ)*M))^2 := by gcongr
      _ = _ := by ring
  have hq_lt : 3*Q < N := by
    have h : 3*(Q : ℝ) < N := calc
      3*(Q : ℝ) ≤ 6*x^q := by linarith only [hQ]
      _ < x^t/2 := by
        have hb := power_budget hx hlarge (C := 12) (a := q) (b := t)
          (by norm_num) (by linarith)
        linarith only [hb]
      _ ≤ _ := hNlo
    exact_mod_cast h
  have hrs_lt : 4*(R*S) < N := by
    have h : 4*T < N := calc
      4*T ≤ 16*x^(r+s) := by linarith only [hT]
      _ < x^t/2 := by
        have hb := power_budget hx hlarge (C := 32) (a := r+s) (b := t)
          (by norm_num) (by linarith)
        linarith only [hb]
      _ ≤ _ := hNlo
    dsimp [T] at h
    exact_mod_cast h
  have hh1 : (truncationOne Y M Q R S : ℝ) ≤ Y*Q*T/M :=
    Nat.floor_le (by positivity)
  have hh2 : (truncationTwo Y M Q R S : ℝ) ≤ Y*Q*T^2/M :=
    Nat.floor_le (by positivity)
  have hh1_lt : 4*truncationOne Y M Q R S < N := by
    have hb : 12*(Y*Q)*T < x := calc
      12*(Y*Q)*T ≤ 12*(2*x^(margin/100+q))*(4*x^(r+s)) := by gcongr
      _ = 96*x^((margin/100+q)+(r+s)) := by
        rw [Real.rpow_add hx0 (margin/100+q) (r+s)]
        ring
      _ < x := by
        simpa only [Real.rpow_one] using
          power_budget hx hlarge (C := 96) (a := (margin/100+q)+(r+s)) (b := 1)
            (by norm_num) (by linarith only [hshort, hrs_exp, htu, hmargin0])
    have h : 4*(truncationOne Y M Q R S : ℝ) < N := calc
      4*(truncationOne Y M Q R S : ℝ) ≤ 4*(Y*Q*T/M) := by linarith only [hh1]
      _ < (N : ℝ) := by
        rw [← mul_div_assoc, div_lt_iff₀ hm0]
        linarith only [hb, hXM]
    exact_mod_cast h
  have hnlo : x^(3/10 : ℝ) ≤ N := by
    have hb := power_budget hx hlarge (C := 2) (a := 3/10) (b := t)
      (by norm_num) (by linarith)
    linarith only [hb, hNlo]
  have hNgt : 1 < N := by omega
  have hnhi : (N : ℝ) ≤ x := hNhi.trans (by
    simpa only [Real.rpow_one] using
      (power_budget hx hlarge (C := 2) (a := t) (b := 1)
        (by norm_num) (by linarith only [htu])).le)
  have htlo (hH : 1 ≤ truncationTwo Y M Q R S) : x^(16/1000 : ℝ) ≤ T^2/2 := by
    have hH' : (1 : ℝ) ≤ truncationTwo Y M Q R S := by exact_mod_cast hH
    have hM : (M : ℝ) ≤ Y*Q*T^2 := by
      simpa only [one_mul] using (le_div_iff₀ hm0).mp (hH'.trans hh2)
    have hb : x ≤ 12*x^(t+(margin/100+q))*T^2 := calc
      x ≤ 3*((N : ℝ)*M) := hXM
      _ ≤ 3*((N : ℝ)*(Y*Q*T^2)) := by gcongr
      _ ≤ 3*((2*x^t)*((2*x^(margin/100+q))*T^2)) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0 t (margin/100+q)]; ring
    have hp : 24*x^((t+(margin/100+q))+16/1000) ≤ x := by
      simpa only [Real.rpow_one] using
        (power_budget hx hlarge (C := 24) (a := (t+(margin/100+q))+16/1000) (b := 1)
          (by norm_num) (by linarith only [hshort, htu, hmargin0])).le
    rw [Real.rpow_add hx0 (t+(margin/100+q)) (16/1000)] at hp
    have hprod : (12*x^(t+(margin/100+q)))*(2*x^(16/1000 : ℝ)) ≤
        (12*x^(t+(margin/100+q)))*T^2 := by
      calc
        _ = 24*(x^(t+(margin/100+q))*x^(16/1000 : ℝ)) := by ring
        _ ≤ x := hp
        _ ≤ _ := hb
    have h := (mul_le_mul_iff_of_pos_left (by positivity : 0 < 12*x^(t+(margin/100+q)))).mp hprod
    linarith only [h]
  have hthi : 16*T^2 ≤ x := calc
    16*T^2 ≤ 256*x^(2*(r+s)) := by linarith only [hT2]
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        (power_budget hx hlarge (C := 256) (a := 2*(r+s)) (b := 1)
          (by norm_num) (by linarith only [hrs_exp, htl])).le
  have hgap : 768*Y*N ≤ (M : ℝ) := by
    have hb : 2304*Y*(N : ℝ)^2 ≤ x := calc
      2304*Y*(N : ℝ)^2 ≤ 2304*x^(margin/100)*(4*x^(2*t)) := by gcongr
      _ = 9216*x^(margin/100+2*t) := by rw [Real.rpow_add hx0]; ring
      _ ≤ _ := by
        simpa only [Real.rpow_one] using
          (power_budget hx hlarge (C := 9216) (a := margin/100+2*t) (b := 1)
            (by norm_num) (by linarith only [hthird, hmargin, shape.s_nonneg])).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (2304*Y*(N : ℝ)^2)/3 := by ring
      _ ≤ x/3 := by linarith only [hb]
      _ ≤ (N : ℝ)*M := hNMlo
      _ = _ := by ring
  let Z : ℝ := x^(margin/8)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hx0 _
  have hyz : Y ≤ Z := hYhi.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hnsz : (N : ℝ)*S*Z ≤ M := by
    have hb : 3*(N : ℝ)^2*S*Z ≤ x := calc
      3*(N : ℝ)^2*S*Z ≤ 3*(4*x^(2*t))*(2*x^s)*Z := by gcongr
      _ = 24*x^(2*t+s+margin/8) := by
        dsimp [Z]
        rw [Real.rpow_add hx0, Real.rpow_add hx0]
        ring
      _ ≤ _ := by
        simpa only [Real.rpow_one] using
          (power_budget hx hlarge (C := 24) (a := 2*t+s+margin/8) (b := 1)
            (by norm_num) (by linarith only [hthird, hmargin])).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (3*(N : ℝ)^2*S*Z)/3 := by ring
      _ ≤ x/3 := by linarith only [hb]
      _ ≤ (N : ℝ)*M := hNMlo
      _ = _ := by ring
  have h8 : (Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2 ≤ (M : ℝ)^2*N := by
    have hb : 9*((Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2)*(N : ℝ) ≤ x^2 := calc
      _ ≤ 9*((2*x^q)*(2*x^r)^8*(2*x^s)^7*Z^2)*(2*x^t) := by gcongr
      _ = 1179648*x^(q+8*r+7*s+margin/4+t) := by
        dsimp [Z]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        have hz : margin / 8 * 2 = margin / 4 := by ring
        rw [hz, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0,
          Real.rpow_add hx0]
        ring_nf
      _ ≤ _ := by
        rw [← Real.rpow_natCast x 2]
        exact (power_budget hx hlarge (by norm_num) (by linarith)).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (9*((Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2)*(N : ℝ))/9 := by ring
      _ ≤ x^2/9 := by linarith only [hb]
      _ ≤ (9*((N : ℝ)*M)^2)/9 := by linarith only [hXM2]
      _ = _ := by ring
  have hSQ : Real.sqrt S ≤ 2*x^(s/2) := by
    rw [Real.sqrt_eq_rpow]
    calc
      (S : ℝ)^(1/2 : ℝ) ≤ (2*x^s)^(1/2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hS (by norm_num)
      _ = (2 : ℝ)^(1/2 : ℝ)*x^(s/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1/2 : ℝ) ≤ 1)
  have h5 : (Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2 ≤ (M : ℝ)^2 := by
    have hb : 9*((Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2)*(N : ℝ)^2 ≤ x^2 := calc
      _ ≤ 9*((2*x^q)*(2*x^r)^5*(2*x^s)^4*(2*x^(s/2))*Z^2)*(4*x^(2*t)) := by gcongr
      _ = 73728*x^(q+5*r+4*s+s/2+margin/4+2*t) := by
        dsimp [Z]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        have hz : margin / 8 * 2 = margin / 4 := by ring
        rw [hz, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0,
          Real.rpow_add hx0, Real.rpow_add hx0]
        ring_nf
      _ ≤ _ := by
        rw [← Real.rpow_natCast x 2]
        exact (power_budget hx hlarge (by norm_num) (by linarith)).le
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (N : ℝ)^2)).mp
    calc
      _ = (9*((Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2)*(N : ℝ)^2)/9 := by ring
      _ ≤ x^2/9 := by linarith only [hb]
      _ ≤ (9*((N : ℝ)*M)^2)/9 := by linarith only [hXM2]
      _ = _ := by ring
  have hE1 : (R : ℝ)*S*(N : ℝ)^(3/2 : ℝ) ≤ x^(1-1/20 : ℝ) := by
    have hN32 : (N : ℝ)^(3/2 : ℝ) ≤ 4*x^(3*t/2) := calc
      _ ≤ (2*x^t)^(3/2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNhi (by norm_num)
      _ = (2 : ℝ)^(3/2 : ℝ)*x^(3*t/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3/2 : ℝ) ≤ (2 : ℕ))
        norm_num [Real.rpow_natCast] at hb
        exact hb
    rw [← Nat.cast_mul]
    calc
      T*(N : ℝ)^(3/2 : ℝ) ≤ (4*x^(r+s))*(4*x^(3*t/2)) := by gcongr
      _ = 16*x^(r+s+3*t/2) := by rw [Real.rpow_add hx0 (r+s) (3*t/2)]; ring
      _ ≤ _ := (power_budget hx hlarge (by norm_num) (by linarith)).le
  refine ⟨⟨hm, hNgt, hq, hr, hs, hY, hyz, hnlo, hnhi, by omega, htlo, hthi, hh2,
    hgap, hnsz, h8, h5⟩, hq_lt, hrs_lt, hh1_lt, ?_, ?_, hE1,
    truncation_saving hx hmargin hYhi⟩
  · have h := floor_ratio (U := (Q : ℝ)*T) (C := 12) hY0 hm0 (by norm_num)
    simpa only [truncationOne, T, mul_assoc, div_div] using h
  · have h := floor_ratio (U := (Q : ℝ)*T^2) (C := 48) hY0 hm0 (by norm_num)
    simpa only [truncationTwo, T, mul_assoc, div_div] using h

theorem scales (margin : ℝ) (hmargin : (1/10^8 : ℝ) ≤ margin) :
    ∀ᶠ X : ℕ in atTop, ∀ {t q r s Y : ℝ} {M N Q R S : ℕ},
      9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape margin t q r s →
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      (X : ℝ)/3 ≤ (N : ℝ)*M → (N : ℝ)*M ≤ 3*(X : ℝ) →
      (Q : ℝ) ≤ 2*(X : ℝ)^q → (R : ℝ) ≤ 2*(X : ℝ)^r → (S : ℝ) ≤ 2*(X : ℝ)^s →
      1 ≤ Y → Y ≤ (X : ℝ)^(margin/100) → ScaleBounds (X : ℝ) margin Y M N Q R S := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10^9)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hpow.eventually (eventually_ge_atTop (2000000 : ℝ))] with X hX hlarge
  intro t q r s Y M N Q R S htl htu shape hm hn hq hr hs hNlo hNhi hNMlo _ hQ hR hS hY hYhi
  exact scales_of_large (by exact_mod_cast hX) hlarge hmargin htl htu shape hm hn hq hr hs
    hNlo hNhi hNMlo hQ hR hS hY hYhi

theorem log_le_power (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ)^C ≤ (X : ℝ)^ε := by
  have h : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ C‖ ≤ 1 * ‖x ^ ε‖ :=
    (isLittleO_log_rpow_rpow_atTop C hε).def one_pos
  have h' : ∀ᶠ x : ℝ in atTop, Real.log x ^ C ≤ x ^ ε := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (0 : ℝ), h] with x hlog hx hb
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx _), one_mul] using hb
  exact tendsto_natCast_atTop_atTop.eventually h'

theorem log_truncation (C margin : ℝ) (hC : 0 ≤ C) (hmargin : 0 < margin) :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ Real.log (X : ℝ)^C ∧ Real.log (X : ℝ)^C ≤ (X : ℝ)^(margin/100) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    log_le_power C (margin/100) (by positivity)] with X hX hhi
  exact ⟨Real.one_le_rpow hX hC, hhi⟩

theorem power_saving_log (δ A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(-δ) ≤ Real.log (X : ℝ)^(-A) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), log_le_power A δ hδ] with X hX hb
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX0 := zero_lt_one.trans hX'
  have hlog := Real.log_pos hX'
  rw [Real.rpow_neg hX0.le, Real.rpow_neg hlog.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hlog _) hb

theorem truncation_saving_log (margin A : ℝ) (hmargin : (1/10^8 : ℝ) ≤ margin) :
    ∀ᶠ X : ℕ in atTop, ∀ {Y : ℝ}, Y ≤ (X : ℝ)^(margin/100) →
      (X : ℝ)^(1/10^10 : ℝ) * Real.sqrt (Y / (X : ℝ)^(margin/8)) ≤
        Real.log (X : ℝ)^(-A) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    power_saving_log (margin/40) A (by linarith only [hmargin])] with X hX hsave
  intro Y hY
  exact (truncation_saving (by exact_mod_cast hX) hmargin hY).trans hsave

end TwinSwitch.Disp

end PsLibTDispScalesScope

section PsLibTDispS1BadScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Bad
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def s1LocalDensity (q r s : ℕ) : ℝ :=
  let w := Nat.lcm (q*r) (q*s)
  (q.totient : ℝ) * w.totient / ((w : ℝ) * ((q*r).totient : ℝ) * ((q*s).totient : ℝ))

/-- The exact factor in the first dispersion mean, even on pairs with
a common factor, is bounded by the reciprocal product times a totient ratio. -/
theorem s1LocalDensity_le (q r s : ℕ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    s1LocalDensity q r s ≤ (2 * Real.log (Nat.gcd r s : ℝ) + 1) / (q*r*s : ℕ) := by
  let a := q*r
  let b := q*s
  let w := Nat.lcm a b
  let g := Nat.gcd r s
  have ha : 0 < a := Nat.mul_pos hq hr
  have hb : 0 < b := Nat.mul_pos hq hs
  have hw : 0 < w := Nat.lcm_pos ha hb
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgd : a.gcd b ∣ w := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  have hprod : a.gcd b * w = a*b := Nat.gcd_mul_lcm a b
  have hφ0 := Nat.totient_gcd_mul_totient_mul a b
  rw [← hprod, Nat.totient_mul_of_dvd hgd] at hφ0
  have hG : a.gcd b = q*g := Nat.gcd_mul_left _ _ _
  have hφN : (q*g).totient * w.totient = a.totient*b.totient := by
    have hGpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    rw [← hG]
    apply Nat.eq_of_mul_eq_mul_left hGpos
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ0
  have hφ : ((q*g).totient : ℝ) * w.totient = (a.totient : ℝ) * b.totient := by exact_mod_cast hφN
  have hwg : w*g = q*r*s := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hG] at hprod
    exact (show q * (w*g) = q*g*w by ring).trans (hprod.trans (by unfold a b; ring))
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφqg : (0 : ℝ) < (q*g).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hg)
  have hφw : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hφge : (q.totient : ℝ) * g.totient ≤ (q*g).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q g
  calc
    _ = (q.totient : ℝ) / ((w : ℝ) * (q*g).totient) := by
      change ((q.totient : ℝ) * w.totient) / ((w : ℝ) * a.totient * b.totient) = _
      rw [mul_assoc (w : ℝ), ← hφ]
      field_simp
    _ ≤ (q.totient : ℝ) / ((w : ℝ) * ((q.totient : ℝ) * g.totient)) := by
      apply div_le_div_of_nonneg_left hφq.le (mul_pos hwR (mul_pos hφq hφg))
      gcongr
    _ = ((g : ℝ) / g.totient) / (q*r*s : ℕ) := by
      rw [← hwg]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_totient_le_two_log_add_one g hg) (Nat.cast_nonneg _)

lemma card_multiples_Icc (B p : ℕ) (hp : 0 < p) :
    ((Icc 1 B).filter (fun n => p ∣ n)).card = B / p := by
  let j : ℕ ↪ ℕ := ⟨fun n => p*n, fun a b h => Nat.eq_of_mul_eq_mul_left hp h⟩
  have hEq : (Icc 1 B).filter (fun n => p ∣ n) = (Icc 1 (B/p)).map j := by
    ext n
    simp only [mem_filter, mem_Icc, mem_map]
    constructor
    · rintro ⟨⟨hn0, hnB⟩, ⟨t, rfl⟩⟩
      have ht : 1 ≤ t := by
        by_contra h
        have hz : t = 0 := by omega
        simp [hz] at hn0
      exact ⟨t, ⟨ht, (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hnB)⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      change (1 ≤ p*t ∧ p*t ≤ B) ∧ p ∣ p*t
      exact ⟨⟨Nat.mul_pos hp ht, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp htB⟩,
        dvd_mul_right p t⟩
  rw [hEq, card_map]
  simp [Nat.card_Icc]

/-- Pairs of rough integers below T with a common factor are sparse. -/
lemma card_rough_bad_pairs_le (S : Finset ℕ) (W T : ℕ) (hW : 2 ≤ W)
    (hS : S ⊆ Icc 1 T) (hRough : ∀ n ∈ S, ∀ p, p.Prime → p ∣ n → W ≤ p) :
    (((S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2).card : ℝ) ≤
      (T : ℝ) ^ 2 / ((W - 1 : ℕ) : ℝ) := by
  let D := (S ×ˢ S).filter fun z => ¬ Nat.Coprime z.1 z.2
  let U (p : ℕ) := S.filter (fun n => p ∣ n)
  let P := Icc W T
  have hCover : D ⊆ P.biUnion (fun p => U p ×ˢ U p) := by
    intro z hz
    obtain ⟨hzS, hzC⟩ := mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := mem_product.mp hzS
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show z.1.gcd z.2 ≠ 1 from hzC)
    have hd1 := hpd.trans (Nat.gcd_dvd_left _ _)
    have hd2 := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpW := hRough z.1 hz1 p hp hd1
    have hpT := (Nat.le_of_dvd (mem_Icc.mp (hS hz1)).1 hd1).trans (mem_Icc.mp (hS hz1)).2
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hpW, hpT⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hz1, hd1⟩, mem_filter.mpr ⟨hz2, hd2⟩⟩⟩
  have hcardM (p : ℕ) (hp : p ∈ P) : (U p).card ≤ T / p := by
    rw [← card_multiples_Icc T p (by have := (mem_Icc.mp hp).1; omega)]
    exact card_le_card (fun n hn => mem_filter.mpr ⟨hS (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
  have hcoverN : D.card ≤ ∑ p ∈ P, (U p).card * (U p).card := by
    refine (card_le_card hCover).trans ?_
    simpa only [card_product] using (Finset.card_biUnion_le (s := P) (t := fun p => U p ×ˢ U p))
  have hcoverR : (D.card : ℝ) ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := by
    exact_mod_cast hcoverN
  have hPQ : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((W - 1 : ℕ) : ℝ) := by
    by_cases hWT : W ≤ T
    · have hIt : P = Ico W (T+1) := by ext p; simp [P]
      rw [hIt]
      let F (p : ℕ) : ℝ := (1 : ℝ) / ((p - 1 : ℕ) : ℝ)
      calc
        _ ≤ ∑ p ∈ Ico W (T+1), (F p - F (p+1)) := by
          apply sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := hW.trans (mem_Ico.mp hp).1
          have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
          have hp0 : (0 : ℝ) < p := by linarith
          unfold F
          rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          calc
            _ = ((1 : ℝ) / p) / p := by rw [pow_two, div_div]
            _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) / p := by
              exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (sub_pos.mpr hpR) (by linarith)) hp0.le
            _ = _ := by
              field_simp [hp0.ne', (sub_pos.mpr hpR).ne']; ring
        _ = F W - F (T+1) := by
          simpa only [neg_sub_neg] using sum_Ico_sub (fun p => -F p) (show W ≤ T+1 by omega)
        _ ≤ _ := sub_le_self _ (by unfold F; positivity)
    · have hEmpty : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hWT ((mem_Icc.mp hp).1.trans (mem_Icc.mp hp).2)
      rw [hEmpty, sum_empty]
      positivity
  change (D.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, ((U p).card : ℝ) * (U p).card := hcoverR
    _ ≤ ∑ p ∈ P, (T : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
      have hc : ((U p).card : ℝ) ≤ (T : ℝ) / p := by
        rw [le_div_iff₀ hp0]
        exact_mod_cast (Nat.le_div_iff_mul_le (by exact_mod_cast hp0)).mp (hcardM p hp)
      calc
        _ ≤ ((T : ℝ) / p) * ((T : ℝ) / p) := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [div_mul_div_comm, ← pow_two, pow_two]; ring
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hPQ (sq_nonneg _)


lemma norm_s1PairMean_eq (I : Finset ℕ) (L q r s M : ℕ) :
    ‖s1PairMean I L q r s M‖ =
      (M : ℝ) * ‖bumpHat 0‖ * s1LocalDensity q r s * ‖s1Energy I L q‖ := by
  let w := Nat.lcm (q*r) (q*s)
  have hloc : ((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) =
      (s1LocalDensity q r s : ℂ) := by
    unfold s1LocalDensity
    push_cast
    rfl
  have hp : 0 ≤ s1LocalDensity q r s := by unfold s1LocalDensity; positivity
  have hlo : ‖((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ)))‖ =
      s1LocalDensity q r s := by rw [hloc, Complex.norm_real, Real.norm_of_nonneg hp]
  dsimp only [w] at hlo
  unfold s1PairMean
  dsimp only
  simp only [norm_mul, Complex.norm_natCast, hlo]

/-- The complete contribution from noncoprime secondary moduli is small
relative to their roughness cutoff. -/
theorem norm_zeroOneFull_sub_fixedZero1_le (I T : Finset ℕ) (β : ℕ → ℂ)
    (Q M L R W : ℕ) (E : ℕ → ℝ) (B : ℝ)
    (hR : 1 ≤ R) (hW : 2 ≤ W) (hB : 0 ≤ B)
    (hT : T ⊆ Icc R (4*R)) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B)
    (hRough : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → W ≤ p)
    (hE : ∀ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖ ≤ E q) :
    ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (16 * (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
        ((W-1 : ℕ) : ℝ)) * ∑ q ∈ ETwo.qWindow Q, E q / (q : ℝ) := by
  have hT0 (t : ℕ) (ht : t ∈ T) : 0 < t := hR.trans (mem_Icc.mp (hT ht)).1
  have hT' : T ⊆ Icc 1 (4*R) := fun t ht =>
    mem_Icc.mpr ⟨hT0 t ht, (mem_Icc.mp (hT ht)).2⟩
  let Bad := (T ×ˢ T).filter fun p => ¬ Nat.Coprime p.1 p.2
  have hBad : (Bad.card : ℝ) ≤ ((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ) :=
    card_rough_bad_pairs_le T W (4*R) hW hT' hRough
  have hLogR : 0 ≤ Real.log ((4*R : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*R by omega))
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [zeroOneFull_sub_fixedZero1 I T β Q M L hT0, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hEnn := (norm_nonneg _).trans (hE q hq)
  have hbump : ‖bumpC ((q : ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  let f (p : ℕ × ℕ) := β p.1 * conj (β p.2) * s1PairMean I L q p.1 p.2 M
  let A := (M : ℝ) * ‖bumpHat 0‖ * B^2 * (2*Real.log ((4*R : ℕ) : ℝ)+1) /
    ((q : ℝ) * (R : ℝ)^2) * E q
  have hAnn : 0 ≤ A := by unfold A; positivity
  have hfEq : (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s)) =
      ∑ p ∈ Bad, f p := by
    unfold Bad
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    by_cases h : Nat.Coprime r s <;> simp [h]
  have hf (p : ℕ × ℕ) (hp : p ∈ Bad) : ‖f p‖ ≤ A := by
    obtain ⟨hpT, _⟩ := mem_filter.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hpT
    have hr0 := hT0 p.1 hr
    have hs0 := hT0 p.2 hs
    have hg := Nat.gcd_pos_of_pos_left p.2 hr0
    have hgT := (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left p.1 p.2)).trans (mem_Icc.mp (hT hr)).2
    have hlog := Real.log_le_log (by exact_mod_cast hg : (0 : ℝ) < p.1.gcd p.2)
      (by exact_mod_cast hgT : (p.1.gcd p.2 : ℝ) ≤ ((4*R : ℕ) : ℝ))
    have hrd : (R : ℝ) ≤ p.1 := by exact_mod_cast (mem_Icc.mp (hT hr)).1
    have hsd : (R : ℝ) ≤ p.2 := by exact_mod_cast (mem_Icc.mp (hT hs)).1
    have hD : (q : ℝ) * (R : ℝ)^2 ≤ ((q*p.1*p.2 : ℕ) : ℝ) := by
      push_cast
      rw [pow_two, mul_assoc]
      gcongr
    have hloc : s1LocalDensity q p.1 p.2 ≤
        (2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2) := by
      apply (s1LocalDensity_le q p.1 p.2 hq0 hr0 hs0).trans
      have hlog' : 2*Real.log (p.1.gcd p.2 : ℝ)+1 ≤ 2*Real.log ((4*R : ℕ) : ℝ)+1 := by linarith
      apply (div_le_div_of_nonneg_right hlog' (Nat.cast_nonneg _)).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    have hloc0 : 0 ≤ s1LocalDensity q p.1 p.2 := by unfold s1LocalDensity; positivity
    have hf1 : ‖β p.1‖ * ‖β p.2‖ ≤ B^2 := by
      rw [pow_two]
      exact mul_le_mul (hβ _ hr) (hβ _ hs) (norm_nonneg _) hB
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_s1PairMean_eq]
    calc
      _ ≤ B^2 * ((M : ℝ) * ‖bumpHat 0‖ *
          ((2*Real.log ((4*R : ℕ) : ℝ)+1)/((q : ℝ)*(R : ℝ)^2)) * E q) := by
        gcongr
        exact hE q hq
      _ = _ := by unfold A; ring
  change ‖bumpC ((q : ℝ) / Q) * (∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else f (r,s))‖ ≤ _
  rw [hfEq, norm_mul]
  apply (mul_le_mul_of_nonneg_right hbump (norm_nonneg _)).trans
  rw [one_mul]
  calc
    _ ≤ ∑ _p ∈ Bad, A := (norm_sum_le _ _).trans (sum_le_sum hf)
    _ = (Bad.card : ℝ) * A := by simp
    _ ≤ (((4*R : ℕ) : ℝ)^2 / ((W-1 : ℕ) : ℝ)) * A := mul_le_mul_of_nonneg_right hBad hAnn
    _ = _ := by
      unfold A
      push_cast
      have hrne : (R : ℝ) ≠ 0 := hR0.ne'
      field_simp [hrne]; ring

end

end TwinSwitch.Disp

end PsLibTDispS1BadScope

section PsLibTEOneBoundScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneBound
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

def firstFrequencyLogFactor (Q N T L : ℕ) : ℝ :=
  (L : ℝ)^2 * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) *
    totientHarmonicBound (3*Q) * (1 + Real.log ((2*N : ℕ) : ℝ))

lemma card_firstFrequencyIndices (H : ℕ) : (firstFrequencyIndices H).card = 2 * H := by
  have hset : firstFrequencyIndices H = (Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h; simp [firstFrequencyIndices, and_comm]
  have hzero : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hset, card_erase_of_mem hzero, Int.card_Icc]
  omega

lemma reciprocalBound_le_two (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ 2*N) :
    reciprocalBound n ≤ 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hN1
  have hlog0 : 0 ≤ Real.log ((2*N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2*N : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hnN)
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    calc _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt
          ((by exact_mod_cast hnN : (n : ℝ) ≤ ((2*N : ℕ) : ℝ)).trans
            (by push_cast; linarith))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  unfold reciprocalBound
  calc
    _ ≤ 2 + 2 * (2 * Real.sqrt (N : ℝ)) * (1 + 2 * (Real.log ((2*N : ℕ) : ℝ) + 2)) := by
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hlog0]

lemma s1_harmonic_modulus_bounds (T : ℕ) (U : Finset ℕ) (β : ℕ → ℂ)
    (B : ℝ) (hT : 1 ≤ T) (hU : U ⊆ Icc T (4*T)) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ U, ‖β t‖ ≤ B) :
    (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B ∧
    (∑ t ∈ U, ‖β t‖ / (t.totient : ℝ)) ≤ 4 * B * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog0 : 0 ≤ Real.log ((4*T : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*T by omega))
  have hc : U.card ≤ 4*T := by
    refine (card_le_card hU).trans ?_
    rw [Nat.card_Icc]
    omega
  have hraw : (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B := by
    calc
      _ ≤ ∑ _t ∈ U, B / (T : ℝ) := by
        apply sum_le_sum
        intro t ht
        have htt := (mem_Icc.mp (hU ht)).1
        exact (div_le_div_of_nonneg_right (hβ t ht) (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left hB hT0 (by exact_mod_cast htt))
      _ = (U.card : ℝ) * (B / (T : ℝ)) := by simp
      _ ≤ ((4*T : ℕ) : ℝ) * (B / (T : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  refine ⟨hraw, ?_⟩
  have hPhi (t : ℕ) (ht : t ∈ U) :
      (t : ℝ) / t.totient ≤ 2 * Real.log ((4*T : ℕ) : ℝ) + 1 := by
    have ht0 : 0 < t := hT.trans (mem_Icc.mp (hU ht)).1
    refine (SwitchSqrt.div_totient_le_two_log_add_one t ht0).trans ?_
    linarith [Real.log_le_log (by exact_mod_cast ht0)
      (by exact_mod_cast (mem_Icc.mp (hU ht)).2 : (t : ℝ) ≤ ((4*T : ℕ) : ℝ))]
  calc
    _ ≤ ∑ t ∈ U, (‖β t‖ / (t : ℝ)) * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
      apply sum_le_sum
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hT.trans (mem_Icc.mp (hU ht)).1))
      calc
        _ = (‖β t‖ / (t : ℝ)) * ((t : ℝ) / t.totient) := by field_simp [ht0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPhi t ht) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hraw (by positivity)

set_option maxHeartbeats 1200000 in
/-- The first frequency error in the scale convention used by dispersion. -/
theorem norm_firstFrequency_scaled_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x margin Y B M₀ : ℝ) (M N Q R S L : ℕ)
        (I U : Finset ℕ) (β : ℕ → ℂ),
        ScaleBounds x margin Y M N Q R S →
        1 ≤ Y → 1 ≤ M → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 0 ≤ B → |M₀| ≤ M →
        I ⊆ (Ioc N (2*N)).filter Nat.Prime → U ⊆ Icc (R*S) (4*(R*S)) →
        (∀ t ∈ U, ‖β t‖ ≤ B) →
        ‖firstFrequency I U β Q M (truncationOne Y M Q R S) L M₀‖ ≤
          ((N : ℝ)^2 / Q) *
            (C * B^2 * Y^2 * ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M *
              firstFrequencyLogFactor Q N (R*S) L) := by
  obtain ⟨C, hC, hSmooth⟩ := norm_firstFrequency_smooth_le
  refine ⟨3072*C, by positivity, ?_⟩
  intro x margin Y B M₀ M N Q R S L I U β hScale hY hM hQ hR hS hB hM₀ hI hU hβ
  let T := R*S
  let H := truncationOne Y M Q R S
  let K := 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ))
  have hT : 1 ≤ T := Nat.mul_pos hR hS
  have hN : 1 ≤ N := by have := hScale.q_lt; omega
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : (1 : ℝ) ≤ ((2*N : ℕ) : ℝ))
    unfold K
    positivity
  have hI' : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K := by
    intro n hn
    obtain ⟨hni, hnp⟩ := mem_filter.mp (hI hn)
    obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hni
    have h1 := hScale.q_lt
    have h2 : 4 * H < N := hScale.hOne_lt
    exact ⟨hnp, h1.trans hnL, by omega, by omega, reciprocalBound_le_two N n hN (by omega) hnU⟩
  have hU' : ∀ r ∈ U, T ≤ r ∧ ∀ n ∈ I, r < n := by
    intro r hr
    refine ⟨(mem_Icc.mp (hU hr)).1, ?_⟩
    intro n hn
    exact ((mem_Icc.mp (hU hr)).2.trans_lt hScale.rs_lt).trans
      (mem_Ioc.mp (mem_filter.mp (hI hn)).1).1
  have hbound := hSmooth I U β Q T M H L M₀ K hQ hT hK hI' hU'
  have hCardI : I.card ≤ N := by
    have hh : I ⊆ Ioc N (2*N) := hI.trans (filter_subset _ _)
    refine (card_le_card hh).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hF : ∑ f ∈ Icc 1 L, (f : ℝ) ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) := sum_le_sum (fun _ h => by exact_mod_cast (mem_Icc.mp h).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  have hH : (H : ℝ) ≤ Y * Q * T / M := by unfold H truncationOne T; exact Nat.floor_le (by positivity)
  have hosc : firstFrequencyOscillation Q T M H M₀ ≤ 4*Y := by
    have hp0 : (0 : ℝ) < (Q : ℝ) * T := by positivity
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    unfold firstFrequencyOscillation
    calc
      _ ≤ 1 + (Y * Q * T / M) * ((M : ℝ) + (M : ℝ) + 1) / ((Q : ℝ) * T) := by
        gcongr
      _ = 1 + Y * ((M : ℝ) + M + 1) / M := by field_simp
      _ ≤ _ := by
        have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hR : ((M : ℝ) + M + 1) / M ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
        have hYR := mul_le_mul_of_nonneg_left hR (show 0 ≤ Y by linarith)
        rw [← mul_div_assoc] at hYR
        linarith
  obtain ⟨hUr, hUs⟩ := s1_harmonic_modulus_bounds T U β B hT hU hB hβ
  have hHt : ((firstFrequencyIndices H).card : ℝ) ≤ 2 * (Y * Q * T / M) := by
    rw [card_firstFrequencyIndices, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  have hLog : 0 ≤ totientHarmonicBound (3*Q) := by
    unfold totientHarmonicBound
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Q by omega) : (1 : ℝ) ≤ ((3*Q : ℕ) : ℝ))
    positivity
  have hOsc0 : 0 ≤ firstFrequencyOscillation Q T M H M₀ := by
    unfold firstFrequencyOscillation
    positivity
  apply hbound.trans
  calc
    _ ≤ (L : ℝ)^2 * (N : ℝ)^2 * (4*B) * (4*B*(2*Real.log ((4*T : ℕ) : ℝ)+1)) *
        (2*(Y*Q*T/M)) * totientHarmonicBound (3*Q) * (C*(4*Y)/(Q : ℝ)^2) * K := by
      gcongr
    _ = _ := by
      unfold K firstFrequencyLogFactor
      change _ = ((N : ℝ)^2/Q) * ((3072*C)*B^2*Y^2*(T : ℝ)*Real.sqrt (N : ℝ)/M *
        ((L : ℝ)^2*(2*Real.log ((4*T : ℕ) : ℝ)+1)*totientHarmonicBound (3*Q)*
          (1+Real.log ((2*N : ℕ) : ℝ))))
      have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
      field_simp [hQ0]; ring

theorem scale_eOne_saving {x margin Y : ℝ} {M N Q R S : ℕ}
    (hx : 0 < x) (hN : 0 < N) (hM : 0 < M) (hNM : x/3 ≤ (N : ℝ)*M)
    (hScale : ScaleBounds x margin Y M N Q R S) :
    ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M ≤ 3 * x^(-(1/20) : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (N : ℝ)^(3/2 : ℝ) = Real.sqrt (N : ℝ) * N := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (N : ℝ) ^ ((1/2 : ℝ) + 1) := by norm_num
      _ = (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNR _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = ((R : ℝ)*S*(N : ℝ)^(3/2 : ℝ)) / ((N : ℝ)*M) := by
      rw [hpow, Nat.cast_mul]
      field_simp
    _ ≤ x^(1-1/20 : ℝ) / ((N : ℝ)*M) :=
      div_le_div_of_nonneg_right hScale.eOne (by positivity)
    _ ≤ x^(1-1/20 : ℝ) / (x/3) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity) hNM
    _ = 3 * (x^(1-1/20 : ℝ) / x^(1 : ℝ)) := by rw [Real.rpow_one, div_div_eq_mul_div]; ring
    _ = _ := by rw [← Real.rpow_sub hx]; norm_num

end

end TwinSwitch.Disp

end PsLibTEOneBoundScope

section PsLibTDispS1EnergyScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Energy
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

lemma s1_card_short {I : Finset ℕ} {N : ℕ} (hI : I ⊆ Ioc N (2*N)) :
    (I.card : ℝ) ≤ N := by
  exact_mod_cast (card_le_card hI).trans
    (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)

private lemma card_residue_slice {I : Finset ℕ} {U q : ℕ}
    (hI : ∀ n ∈ I, n ≤ U) (i : ℕ) :
    (I.filter (fun j => i ≡ j [MOD q])).card ≤ U/q+1 := by
  rw [← card_range (U/q+1)]
  refine card_le_card_of_injOn (fun j => j/q) ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hI j (mem_filter.mp hj).1)))
  · intro j hj k hk he
    have hd : j % q = k % q := ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
    have h₁ := Nat.mod_add_div j q
    have h₂ := Nat.mod_add_div k q
    change j/q = k/q at he
    rw [he, hd] at h₁
    exact h₁.symm.trans h₂

private lemma classPartial_square_le {q : ℕ} [NeZero q] (I : Finset ℕ) (L : ℕ) :
    (∑ b : ZMod q, ‖classPartial I (· ≤ L) b‖^2) ≤
      ∑ b : ZMod q, ‖classPartial I (fun _ => True) b‖^2 := by
  have hp (P : ℕ → Prop) : (∑ b : ZMod q, ‖classPartial I P b‖^2) =
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)).re := by
    simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hp, hp, classPartial_pair, classPartial_pair]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro χ _
  by_cases hχ : χ.conductor ≤ L
  · simp [hχ]
  · simp only [hχ, ite_false, map_zero, zero_mul, Complex.zero_re, ite_true]
    simp only [Complex.zero_im, mul_zero, sub_zero]
    rw [← Complex.mul_re, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- The low-conductor energy is bounded by the count of short pairs in the same residue class. -/
lemma norm_s1Energy_le {I : Finset ℕ} {N q L : ℕ}
    (hI : I ⊆ Ioc N (2*N)) (hq : 0 < q) (hqN : q ≤ N)
    (hu : ∀ n ∈ I, Nat.Coprime n q) :
    ‖s1Energy I L q‖ ≤ 3*(N:ℝ)^2/q := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (P : ℕ → Prop) :
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)) =
      ((∑ b : ZMod q, ‖classPartial I P b‖^2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn (P : ℕ → Prop) :
      ‖∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)‖ =
        ∑ b : ZMod q, ‖classPartial I P b‖^2 := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [s1Energy_eq, hn]
  refine (classPartial_square_le I L).trans ?_
  rw [← hn]
  simp_rw [classPartial_true I hu]
  rw [classCount_pair]
  refine (norm_sum_le _ _).trans ?_
  have hc (i : ℕ) : ‖∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0‖ ≤
      2*(N:ℝ)/q+1 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have h := Nat.cast_le (α := ℝ) |>.mpr
      (card_residue_slice (q := q) (fun n hn => (mem_Ioc.mp (hI hn)).2) i)
    push_cast at h
    have hnq : (((2*N)/q : ℕ):ℝ) ≤ (((2*N):ℕ):ℝ)/q := Nat.cast_div_le
    push_cast at hnq
    exact h.trans (by linarith)
  have hsum := sum_le_sum fun i (_hi : i ∈ I) => hc i
  simp only [sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (s1_card_short hI) (by positivity)).trans ?_)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqN' : (q:ℝ) ≤ N := by exact_mod_cast hqN
  apply (le_div_iff₀ hq0).mpr
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hqN' (Nat.cast_nonneg (α := ℝ) N)]

lemma s1_qWindow_card (Q : ℕ) : ((ETwo.qWindow Q).card : ℝ) ≤ 3*Q := by
  exact_mod_cast (card_filter_le _ _).trans
    (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)

lemma s1Energy_div_sum_le (I : Finset ℕ) (N Q L : ℕ) (hQ : 0 < Q)
    (hI : I ⊆ Ioc N (2*N)) (hQN : 3*Q ≤ N)
    (hu : ∀ q ∈ ETwo.qWindow Q, ∀ n ∈ I, Nat.Coprime n q) :
    (∑ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖ / (q:ℝ)) ≤ 36*(N:ℝ)^2/Q := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ ETwo.qWindow Q, 12*(N:ℝ)^2/(Q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq', hmin, _⟩ := mem_filter.mp hq
      have hq0 := (mem_Icc.mp hq').1
      have hq0' : (0:ℝ) < q := by exact_mod_cast hq0
      have hmin' : (Q:ℝ) ≤ 2*q := by exact_mod_cast hmin
      have hi : (1:ℝ)/q ≤ 2/Q := by
        rw [div_le_div_iff₀ hq0' hQ', one_mul]
        exact hmin'
      calc
        _ ≤ (3*(N:ℝ)^2/q)/q := div_le_div_of_nonneg_right
          (norm_s1Energy_le hI hq0 ((mem_Icc.mp hq').2.trans hQN) (hu q hq)) hq0'.le
        _ = 3*(N:ℝ)^2*(1/q)^2 := by ring
        _ ≤ 3*(N:ℝ)^2*(2/Q)^2 := by gcongr
        _ = _ := by ring
    _ = ((ETwo.qWindow Q).card:ℝ) * (12*(N:ℝ)^2/(Q:ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (3*(Q:ℝ)) * (12*(N:ℝ)^2/(Q:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (s1_qWindow_card Q) (by positivity)
    _ = _ := by field_simp; ring

end TwinSwitch.Disp

end PsLibTDispS1EnergyScope

section PsLibTDispS1ScaleScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Scale
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset SwitchSqrt
open scoped Classical

namespace TwinSwitch.Disp

private lemma s1_totient_inv_le {x : ℝ} {q t Q D : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hQ : 0 < Q) (hD : 0 < D)
    (hq' : (q:ℝ) ≤ x) (ht' : (t:ℝ) ≤ x) (hqt : Q ≤ 2*q) (hdt : D ≤ t) :
    (1:ℝ)/((q*t).totient:ℝ) ≤ (8*(1+Real.log x))/((Q:ℝ)*D) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hφ : (0:ℝ) < (q*t).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq ht)
  have hlog : (q:ℝ)*t / ((q*t).totient:ℝ) ≤ 4*(1+Real.log x) := by
    rw [← Nat.cast_mul]
    refine (div_totient_le_two_log_add_one (q*t) (Nat.mul_pos hq ht)).trans ?_
    rw [Nat.cast_mul, Real.log_mul hq0.ne' ht0.ne']
    linarith [Real.log_le_log hq0 hq', Real.log_le_log ht0 ht']
  have hd : (Q:ℝ)*D ≤ 2*((q:ℝ)*t) := by
    calc
      _ ≤ (2*(q:ℝ))*t := mul_le_mul (by exact_mod_cast hqt) (by exact_mod_cast hdt)
        hD0.le (by positivity)
      _ = _ := by ring
  apply (div_le_div_iff₀ hφ (mul_pos hQ0 hD0)).mpr
  rw [one_mul]
  have hh := (div_le_iff₀ hφ).mp hlog
  linarith

/-- Both parts of the first smooth moment have the same dispersion scale. -/
theorem firstOne_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → L < W → 2 ≤ W →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ K) →
      0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (1+(L:ℝ))^6 * (1+Real.log x)^2 *
          ((K:ℝ)/M + 1/W) := by
  obtain ⟨C,hC,h⟩ := norm_firstOne_sub_zeroOneFull
  refine ⟨3072*C+4608,by positivity,?_⟩
  intro x margin Y B M N Q R S L W K I T β sc hLW hW hi hT hr hτ hB hβ
  let D := R*S
  have g : S2Good I T Q D L W := by
    refine ⟨sc.eTwo.hq,sc.eTwo.tpos,hLW,?_,?_⟩
    · intro i h
      exact ⟨(hi i h).1, sc.q_lt.trans (hi i h).2.1, sc.rs_lt.trans (hi i h).2.1⟩
    · intro s h
      obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
      exact ⟨hs,hs',hr s h⟩
  have hI : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
  have hcI := s1_card_short hI
  have hcT : (T.card:ℝ) ≤ 4*(D:ℝ) := by
    exact_mod_cast (card_le_card (fun t ht => (g.secondary t ht).1 : T ⊆ Icc D (4*D))).trans
      (show (Icc D (4*D)).card ≤ 4*D by
        have := g.hR
        rw [Nat.card_Icc]
        omega)
  have hQ : (0:ℝ) < Q := by exact_mod_cast g.hQ
  have hD : (0:ℝ) < D := by exact_mod_cast g.hR
  have hM : (0:ℝ) < M := by exact_mod_cast sc.eTwo.hm
  have hW0 : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast sc.eTwo.hn.le).trans sc.eTwo.hnhi
  have hlog := Real.log_nonneg hx
  let U := 1+Real.log x
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hqx (q : ℕ) (hq : q ∈ ETwo.qWindow Q) : (q:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.q_lt.le)).trans
      sc.eTwo.hnhi
  have hdx : ((4*D:ℕ):ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr sc.rs_lt.le).trans sc.eTwo.hnhi
  have htx (t : ℕ) (ht : t ∈ T) : (t:ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp (g.secondary t ht).1).2).trans hdx
  have hφ (q : ℕ) (hq : q ∈ ETwo.qWindow Q) (t : ℕ) (ht : t ∈ T) :
      (1:ℝ)/((q*t).totient:ℝ) ≤ (8*U)/((Q:ℝ)*D) :=
    s1_totient_inv_le (S2Good.mod_pos hq) (g.sec_pos ht) g.hQ g.hR
      (hqx q hq) (htx t ht) (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary t ht).1).1
  have hdv (q : ℕ) (hq : q ∈ ETwo.qWindow Q) (r : ℕ) (hr' : r ∈ T)
      (s : ℕ) (hs' : s ∈ T) :
      ((q*r).lcm (q*s)).divisors.card ≤ K := by
    apply hτ
    have hpos := Nat.mul_pos (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hr'))
      (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs'))
    calc
      _ ≤ (((q*r)*(q*s):ℕ):ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      _ ≤ x^4 := by
        push_cast
        rw [show x^4 = (x*x)*(x*x) by ring]
        gcongr
        · exact hqx q hq
        · exact htx r hr'
        · exact hqx q hq
        · exact htx s hs'
      _ ≤ x^10 := pow_le_pow_right₀ hx (by norm_num)
  let A := B^2*C*(L:ℝ)^6*(K:ℝ)*(N:ℝ)^2*((8*U)/((Q:ℝ)*D))^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE₁ : ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
      (N:ℝ)^2/Q * (3072*C) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) := by
    refine (h I T β Q M L sc.eTwo.hm (fun t ht => ⟨g.sec_pos ht,(g.secondary t ht).2.1⟩)
      (fun _ hq _ ht => g.conductor hq ht) (fun _ hq _ ht => g.short_both hq ht)).trans ?_
    calc
      _ ≤ ∑ _q ∈ ETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, A := by
        refine sum_le_sum fun q hq => sum_le_sum fun r hr' => sum_le_sum fun s hs' => ?_
        rw [show A = B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2 *
          ((8*U)/((Q:ℝ)*D))*((8*U)/((Q:ℝ)*D))) by dsimp [A]; ring]
        rw [show ∀ a b c : ℝ, a / (b*c) = a * (1/b) * (1/c) by intros; ring]
        let V := (8*U)/((Q:ℝ)*D)
        let Vr := (1:ℝ)/((q*r).totient:ℝ)
        let Vs := (1:ℝ)/((q*s).totient:ℝ)
        have hVr : 0 ≤ Vr := by dsimp [Vr]; positivity
        have hVs : 0 ≤ Vs := by dsimp [Vs]; positivity
        have hV : 0 ≤ V := by dsimp [V,U]; positivity
        change ‖β r‖*‖β s‖*(C*(L:ℝ)^2*(((q*r).lcm (q*s)).divisors.card:ℝ)*
            ((L:ℝ)^2*I.card)^2*Vr*Vs) ≤
          B*B*(C*(L:ℝ)^2*(K:ℝ)*((L:ℝ)^2*N)^2*V*V)
        gcongr <;> first | exact hβ r hr' | exact hβ s hs' |
          exact_mod_cast hdv q hq r hr' s hs' | exact hφ q hq r hr' | exact hφ q hq s hs'
      _ ≤ 3*(Q:ℝ)*(4*(D:ℝ)*(4*(D:ℝ)*A)) := by
        simp only [sum_const, nsmul_eq_mul]
        gcongr
        exact s1_qWindow_card Q
      _ = (N:ℝ)^2/Q * (3072*C) * B^2 * (L:ℝ)^6 * U^2 * (K:ℝ) := by
        dsimp [A]
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  have hE₂ : ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
    refine (norm_zeroOneFull_sub_fixedZero1_le I T β Q M L D W
      (fun q => ‖s1Energy I L q‖) B g.hR hW hB (fun t ht => (g.secondary t ht).1)
      hβ hr (fun _ _ => le_rfl)).trans ?_
    have hb : ‖bumpHat 0‖ ≤ 2 := by
      obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
      rw [he, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
      exact hb'
    have hD1n : 0 < 4*D := Nat.mul_pos (by decide) g.hR
    have hD1 : (0:ℝ) < ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
    have hDlog : 2*Real.log ((4*D:ℕ):ℝ)+1 ≤ 2*U := by
      dsimp [U]
      linarith [Real.log_le_log hD1 hdx]
    have hDlog0 : 0 ≤ 2*Real.log ((4*D:ℕ):ℝ)+1 := by
      have h' : (1:ℝ) ≤ ((4*D:ℕ):ℝ) := by exact_mod_cast hD1n
      linarith [Real.log_nonneg h']
    have hWinv : (1:ℝ)/((W-1:ℕ):ℝ) ≤ 2/W := by
      have h' : (0:ℝ) < ↑(W-1) := by exact_mod_cast (show 0 < W-1 by omega)
      have h'' : (2:ℝ) ≤ W := by exact_mod_cast hW
      rw [div_le_div_iff₀ h' hW0, one_mul, Nat.cast_sub (by omega : 1 ≤ W)]
      push_cast
      linarith
    calc
      _ = (16*(M:ℝ)*‖bumpHat 0‖*B^2*(2*Real.log ((4*D:ℕ):ℝ)+1)*
          (1/((W-1:ℕ):ℝ))) * (∑ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖/(q:ℝ)) := by ring
      _ ≤ (16*(M:ℝ)*2*B^2*(2*U)*(2/(W:ℝ)))*(36*(N:ℝ)^2/Q) := by
        gcongr
        exact s1Energy_div_sum_le I N Q L g.hQ hI sc.q_lt.le (fun _ hq => g.short_main hq)
      _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * U * (1/W) := by ring
      _ ≤ _ := by
        have hU' : U ≤ U^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
        have hL' : (1:ℝ) ≤ (1+(L:ℝ))^6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L])
        calc
          _ = (M:ℝ)*(N:ℝ)^2/Q * 4608 * B^2 * 1 * U * (1/W) := by ring
          _ ≤ _ := by gcongr
  calc
    _ ≤ ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ +
        ‖zeroOneFull I T β Q M L - fixedZero1 I T β Q M L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hE₁ hE₂
    _ ≤ (N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (K:ℝ) +
        (M:ℝ)*(N:ℝ)^2/Q * (3072*C+4608) * B^2 * (1+(L:ℝ))^6 * U^2 * (1/W) := by
      apply add_le_add <;> gcongr <;> linarith
    _ = _ := by dsimp [U]; field_simp

end TwinSwitch.Disp

end PsLibTDispS1ScaleScope

section PsLibTDispS1FinalScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Final
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset
open scoped Classical

namespace TwinSwitch.Disp

private lemma s1_scaled_M {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hx : 1 ≤ x) :
    1/(M:ℝ) ≤ x^(-(1/20:ℝ)) := by
  have hy : 1 ≤ 768*Y := by linarith [sc.eTwo.hy]
  have hnm : (N:ℝ) ≤ M := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg N)).trans sc.eTwo.hgap
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1/20:ℝ) ≤ 3/10 by norm_num)
  rw [Real.rpow_neg (zero_le_one.trans hx), one_div]
  exact inv_anti₀ (by positivity) (h.trans (sc.eTwo.hnlo.trans hnm))

private lemma s1_scaled_algebra {A C J K L M W U D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hM : 1/M ≤ U) (hf : K^10*U ≤ D) (hr : K^10/W ≤ D) :
    K^2*(A*C*(K^2)^2*(1+L)^6*J^2*(K/M+1/W)) ≤ A*(128*C)*J^2*L^6*D := by
  have hL' : 1+L ≤ 2*L := by linarith
  have hfirst : K^7/M ≤ D := by
    rw [show K^7/M = K^7*(1/M) by ring]
    exact (mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hM (by positivity) (by positivity)).trans hf
  have hrough : K^6/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hw).trans hr
  calc
    _ ≤ K^2*(A*C*(K^2)^2*(2*L)^6*J^2*(K/M+1/W)) := by gcongr
    _ = A*(64*C)*J^2*L^6*(K^7/M + K^6/W) := by ring
    _ ≤ A*(64*C)*J^2*L^6*(D+D) := by gcongr
    _ = _ := by ring

/-- The first dispersion sum has the same power saving as the mixed and
second moments, with two powers of the divisor bound reserved for Cauchy. -/
theorem firstOne_power :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L P : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      1 ≤ L → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^2*(L:ℝ)^6*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := firstOne_normalized
  refine ⟨128*C,by positivity,?_⟩
  intro x margin u M N Q R S L P I T β sc pb hL hLW hi hT hr hτ hβ
  have hh := h sc hLW (by omega) hi hT hr hτ (by positivity) hβ
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (s1_scaled_algebra (by positivity) hC.le (by exact_mod_cast pb.k_ge)
      (by exact_mod_cast hL) (by positivity) (by positivity)
      (s1_scaled_M sc pb.x_ge) pb.first pb.rough)

end TwinSwitch.Disp

end PsLibTDispS1FinalScope
