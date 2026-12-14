import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers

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
