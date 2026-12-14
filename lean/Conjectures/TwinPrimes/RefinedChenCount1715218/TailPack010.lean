import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedBox
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartTailScales

open Filter TwinSwitch TwinSwitch.RChenDisp

namespace Chen1715.Tail

noncomputable def tailSlack : ℝ := 1 / 40000000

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

set_option maxHeartbeats 2500000 in
 
theorem wide_scales_of_large {x margin t q r s Y : ℝ} {M N Q R S : ℕ}
    (hx : 1 ≤ x) (hlarge : 2000000 ≤ x^(1/10^9 : ℝ))
    (hmargin : (1/10^8 : ℝ) ≤ margin) (htl : 41697/100000 ≤ t) (htu : t ≤ 99999997/200000000)
    (shape : Sieve.AnalyticShape margin t q r s)
    (htq : t + q + margin/100 ≤ 9839/10000)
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
  have hrs_exp : r + s + margin/2 ≤ 1/2 - 3*t/5 := by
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
          (by norm_num) (by linarith only [htq])).le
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
          (by norm_num) (by linarith only [hrs_exp, htl, hmargin0])).le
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

theorem wide_scales (margin : ℝ) (hmargin : (1/10^8 : ℝ) ≤ margin) :
    ∀ᶠ X : ℕ in atTop, ∀ {t q r s Y : ℝ} {M N Q R S : ℕ},
      41697/100000 ≤ t → t ≤ 99999997/200000000 → Sieve.AnalyticShape margin t q r s → t + q + margin/100 ≤ 9839/10000 →
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      (X : ℝ)/3 ≤ (N : ℝ)*M → (N : ℝ)*M ≤ 3*(X : ℝ) →
      (Q : ℝ) ≤ 2*(X : ℝ)^q → (R : ℝ) ≤ 2*(X : ℝ)^r → (S : ℝ) ≤ 2*(X : ℝ)^s →
      1 ≤ Y → Y ≤ (X : ℝ)^(margin/100) → ScaleBounds (X : ℝ) margin Y M N Q R S := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10^9)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hpow.eventually (eventually_ge_atTop (2000000 : ℝ))] with X hX hlarge
  intro t q r s Y M N Q R S htl htu shape htq hm hn hq hr hs hNlo hNhi hNMlo _ hQ hR hS hY hYhi
  exact wide_scales_of_large (by exact_mod_cast hX) hlarge hmargin htl htu shape htq hm hn hq hr hs
    hNlo hNhi hNMlo hQ hR hS hY hYhi

end Chen1715.Tail

end PartTailScales

section PartTailHigh

open Finset Filter BigOperators TwinSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.Tail

noncomputable section

 
def WideDyadicHighDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U Q R S : ℕ) (I J : Finset ℕ),
      41697/100000 ≤ t → t ≤ 99999997/200000000 → Sieve.AnalyticShape (tailSlack/2) t q r s → t + q + (tailSlack/2)/100 ≤ 9839/10000 →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → J ⊆ Icc U (2*U) →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      1 ≤ Q → (Q : ℝ) ≤ 2*(X : ℝ)^q →
      1 ≤ R → (R : ℝ) ≤ 2*(X : ℝ)^r →
      1 ≤ S → (S : ℝ) ≤ 2*(X : ℝ)^s →
      ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
        (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
        (∀ n, ¬ Odd n → α n = 0) →
        (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
        (∀ v w, ¬ Odd (v*w) → β v w = 0) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        ‖∑ u ∈ Icc Q (2*Q), ∑ v ∈ Icc R (2*R), ∑ w ∈ Icc S (2*S),
            α u * β v w * highRect I J (u*v*w) (blockCutoff X A B)‖ ≤
          C * X / (Real.log X)^A

private lemma on_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

 
theorem wide_dyadicHighDistribution (hspec : RChenETwo.SpectralInput) : WideDyadicHighDistribution := by
  intro u hu A B
  let margin := tailSlack/2
  let D := blockErrorPower A B
  let Ccut := blockCutoffPower A B
  have hm : 0 < margin := by norm_num [margin, tailSlack]
  have hm₁ : margin ≤ 1 := by norm_num [margin, tailSlack]
  have hm₀ : (1/10^8 : ℝ) ≤ margin := by norm_num [margin, tailSlack]
  have hδ : 0 < dispDelta margin u := dispDelta_pos hm hu
  obtain ⟨P,hP⟩ := exists_nat_ge (2000 / margin)
  have hP' : 20 ≤ (P : ℝ)*margin/100 := by
    have hh := (div_le_iff₀ hm).mp hP
    linarith
  obtain ⟨C₂,hC₂,hTwo⟩ := mixedTwo_power P
  obtain ⟨C₃,hC₃,hThree⟩ := smoothThree_power hspec P
  have hPB := on_nat (eventually_powerBudget hm hm₁ hu hP')
  have hD₁ := on_nat (eventually_divisor_power_divK (j := 1) hm hu)
  have hDB := on_nat (eventually_divisor_power_divK (j := B) hm hu)
  have hDB' := on_nat (eventually_divisor_power_divK (j := B+1) hm hu)
  have hcut := on_nat (eventually_cutoff_rough Ccut hu)
  have hln := on_nat (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hn₃ := on_nat ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 41697/100000)).eventually
    (eventually_ge_atTop (6 : ℝ)))
  have hsmall₂ := on_nat (eventually_normalize_block_error Ccut 4 D C₂ hδ)
  have hsmall₃ := on_nat (eventually_normalize_block_error Ccut 0 D C₃ hδ)
  have hmain := on_nat (main_power D B Ccut (by simp [D, Ccut, blockErrorPower, blockCutoffPower]))
  obtain ⟨C₁,hC₁,hOne⟩ := firstOne_power
  have hsmall₁ := on_nat (eventually_normalize_block_error Ccut 6 D C₁ hδ)
  refine ⟨blockConstant B, blockConstant_pos B, ?_⟩
  filter_upwards [wide_scales margin hm₀, hPB, hD₁, hDB, hDB', hcut, hln, hn₃,
    hsmall₁, hsmall₂, hsmall₃, hmain, on_nat hThree, eventually_ge_atTop (16 : ℕ)]
    with X hsc pb hτ hτB hτB' hcut' hlog hNlo hep₁ hep₂ hep₃ hv h3 hX
  intro t q r s N U Q R S I J ht₁ ht₂ hshape htq hN₁ hN₂ hNU₁ hNU₂ hJ hi hQ hQ' hR hR' hS hS' a w ha hao hw hwo hwr
  let L : ℕ := blockCutoff X A B
  let K : ℕ := dispK (X : ℝ) margin u
  let W : ℕ := dispW (X : ℝ) u
  let T := (bulkT R S).filter (roughModulus W)
  let β := RChenETwo.splitWeight R S w
  have hx : 1 ≤ (X : ℝ) := pb.x_ge
  have hN3 : 3 ≤ N := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx ht₁
    have hnr : (3 : ℝ) ≤ N := by linarith [hNlo.trans hh, hN₁]
    exact_mod_cast hnr
  have hU : 1 ≤ U := by
    by_contra! h
    have hzero : U = 0 := by omega
    rw [hzero, mul_zero, mul_zero] at hNU₁
    omega
  have hNMlo : (X : ℝ)/3 ≤ (N : ℝ)*U := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (show X ≤ (N*U)*3 by simpa only [mul_comm] using hNU₁)
  have hNMhi : (N : ℝ)*U ≤ 2*(X : ℝ) := by exact_mod_cast hNU₂
  have hY : 1 ≤ dispY (X : ℝ) margin := pb.y_ge
  have sc := hsc ht₁ ht₂ hshape htq hU (by omega : 1 ≤ N) hQ hR hS hN₁ hN₂ hNMlo
    (hNMhi.trans (by linarith)) hQ' hR' hS' hY (le_refl _)
  have hL : 1 ≤ L := hcut'.1
  have hLW : L < W := hcut'.2.1
  have hT : T ⊆ bulkT R S := Finset.filter_subset _ _
  have hTw (z : ℕ) (hz : z ∈ T) : roughModulus W z := (Finset.mem_filter.mp hz).2
  have hTpos : ∀ z ∈ T, 0 < z ∧ Odd z := by
    intro z hz
    obtain ⟨hI,hOdd⟩ := Finset.mem_filter.mp (hT hz)
    exact ⟨sc.eTwo.tpos.trans (Finset.mem_Icc.mp hI).1, hOdd⟩
  have hz : ∀ z ∈ bulkT R S, z ∉ T → β z = 0 := by
    intro z hz hnot
    apply splitWeight_zero_of_not_rough w _ (fun hr => hnot (Finset.mem_filter.mpr ⟨hz,hr⟩))
    intro v _ w' _ hp
    by_contra hn
    apply hp
    intro p hp' hpd
    exact_mod_cast pb.w_le.trans (hwr v w' hn p hp' hpd)
  have hX12 : (12 : ℝ)*(X : ℝ) ≤ (X : ℝ)^10 := by
    have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
    have hPow : (X : ℝ) ≤ (X : ℝ)^9 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ (9 : ℕ) by decide)
    have hX9 : (12 : ℝ) ≤ (X : ℝ)^9 := (by norm_num : (12 : ℝ) ≤ 16).trans (hX16.trans hPow)
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hX9 (by positivity : (0 : ℝ) ≤ X)
  have hτ6 (n : ℕ) (hn : n ≤ 6*U*N) : n.divisors.card ≤ K := by
    have hn' : (n : ℝ) ≤ 6*(U : ℝ)*N := by exact_mod_cast hn
    have hn'' : (n : ℝ) ≤ 12*(X : ℝ) := by nlinarith only [hn',hNMhi]
    simpa only [pow_one] using hτ n (hn''.trans hX12)
  have hτPair (m : ℕ) (hm' : m ∈ Icc 1 (3*U)) (i : ℕ) (hi' : i ∈ I) :
      (m*i-2).divisors.card ≤ K := by
    apply hτ6
    have hh := Nat.mul_le_mul (Finset.mem_Icc.mp hm').2 (hi i hi').2.2
    have hh' : (3*U)*(2*N) = 6*U*N := by ring
    exact (Nat.sub_le _ _).trans (hh.trans_eq hh')
  have hXt : (X : ℝ) ≤ (X : ℝ)^10 :=
    (show (X : ℝ) ≤ 12*(X : ℝ) by linarith).trans hX12
  have hprodT (v w' : ℕ) (hv' : v ∈ Icc R (2*R)) (hw' : w' ∈ Icc S (2*S)) :
      ((v*w' : ℕ) : ℝ) ≤ (X : ℝ)^10 := by
    have hh₀ := Nat.mul_le_mul (Finset.mem_Icc.mp hv').2 (Finset.mem_Icc.mp hw').2
    have hh₁ : v*w' ≤ 4*(R*S) := hh₀.trans_eq (by ring)
    exact (show ((v*w' : ℕ) : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) by exact_mod_cast hh₁).trans
      (sc.eTwo.tbound.trans hXt)
  have hτT (z : ℕ) (hz : z ∈ bulkT R S) : (z : ℝ) ≤ (X : ℝ)^10 := by
    have hh : (z : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    exact hh.trans (sc.eTwo.tbound.trans hXt)
  have hτbulk (z : ℕ) (hz : z ∈ bulkT R S) : z.divisors.card ≤ K := by
    simpa only [pow_one] using hτ z (hτT z hz)
  have hβbound (z : ℕ) (hz : z ∈ T) : ‖β z‖ ≤ (K : ℝ)^2 := by
    have hh := splitWeight_norm_divisors (R := R) w B hS (hTpos z hz).1 hw
    have h' : ‖β z‖ ≤ (K : ℝ) := hh.trans (by exact_mod_cast hτB' z (hτT z (hT hz)))
    exact h'.trans (by have hK : (1 : ℝ) ≤ K := by exact_mod_cast pb.k_ge
                       nlinarith [mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ K by positivity)])
  have hwBound (v : ℕ) (hv' : v ∈ Icc R (2*R)) (w' : ℕ) (hw' : w' ∈ Icc S (2*S)) :
      ‖w v w'‖ ≤ K := (hw v w').trans (by exact_mod_cast hτB _ (hprodT v w' hv' hw'))
  have hqI (q' : ℕ) (hq' : q' ∈ RChenETwo.qWindow Q) (i : ℕ) (hi' : i ∈ I) : i.Coprime q' := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
    exact (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq₁ ((hq₂.trans_lt sc.q_lt).trans (hi i hi').2.1))
  let E : ℝ := (U : ℝ)*N^2/Q/(Real.log (X : ℝ))^D
  have hEcoeff : 0 ≤ (U : ℝ)*N^2/Q := by positivity
  have h₁ : ‖firstOne I T β Q U L - fixedZero1 I T β Q U L‖ ≤ E := by
    have hh := hOne sc pb hL hLW hi hT hTw
      (fun n hn => by simpa only [pow_one] using hτ n hn) hβbound
    exact block_remove_cap (i := 2) (j := 6) (e := 6) pb.k_ge hL hx
      hEcoeff hC₁.le (by decide) le_rfl hh hep₁
  have h₂ : ‖mixedTwo I T β Q U L - fixedZero2 I T β Q U L‖ ≤ E := by
    have hh := hTwo sc pb hm₁ hNMlo hLW hi hT hTw hτ6 hβbound
    exact block_remove_cap (i := 4) (j := 2) (e := 4) pb.k_ge hL hx
      hEcoeff hC₂.le le_rfl (by decide) hh hep₂
  have h₃ : ‖smoothThree I β U Q R S - zero3full I β U Q R S‖ ≤ E := by
    have hh := h3 sc pb hshape.short hN₁ hQ' hN3 hi hT hz hTw hτbulk hτPair hwBound
    exact block_remove_cap (i := 0) (j := 0) (e := 0) pb.k_ge hL hx
      hEcoeff hC₃.le le_rfl le_rfl (by simpa only [pow_zero, mul_one] using hh) hep₃
  have hVmain := hv sc hm₀ hshape.short hN₁ hQ' hi hw
  rw [← highBlock_fold I J a w Q R S L T hT hz
    (fun q' _ hqo => hao q' hqo) (fun v _ w' _ h => hwo v w' h)]
  exact highBlock_envelope I J T a β A B hQ hU hL hJ hT hTpos hz hqI ha
    (zero_lt_one.trans_le hlog) (sc.q_log hlog) (hNMhi.trans (by linarith))
    h₁ h₂ h₃ hVmain

end
end Chen1715.Tail

end PartTailHigh

section PartTailHighGlobal

open Finset Filter Real Dyadic2k.RI TwinSwitch TwinSwitch.RChenDisp
open scoped BigOperators

namespace Chen1715.Tail

private theorem exponent_limits {t q r s : ℝ} (ht : 41697/100000 ≤ t) (ht' : t ≤ 99999997/200000000)
    (h : Sieve.AnalyticShape (tailSlack/2) t q r s) :
    q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 := by
  have hmargin : 0 ≤ tailSlack/2 := by unfold tailSlack; positivity
  have hq := h.q_nonneg
  have hr := h.r_nonneg
  have hs := h.s_nonneg
  have h₁ := h.short
  have h₂ := h.secondSpectral
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem floor_rpow_bound {X : ℕ} (hX : 1 ≤ (X:ℝ)) {a : ℝ} (ha : a ≤ 1) :
    (⌊(X:ℝ)^a⌋₊ : ℝ) ≤ X :=
  (Nat.floor_le (by positivity)).trans ((rpow_le_rpow_of_exponent_le hX ha).trans_eq (rpow_one _))

private theorem dyad_rpow_bound {D X : ℕ} {a : ℝ} {j : ℕ}
    (hX : 1 ≤ (X:ℝ)) (ha : 0 ≤ a) (hD : D = ⌊(X:ℝ)^a⌋₊)
    (hj : j ∈ dyadIndices D) :
    ((2^j : ℕ) : ℝ) ≤ 2*(X:ℝ)^a := by
  have hp : 1 ≤ (X:ℝ)^a := Real.one_le_rpow hX ha
  have hD₁ : 1 ≤ D := by rw [hD]; exact Nat.le_floor hp
  have hD₂ : (D:ℝ) ≤ (X:ℝ)^a := by rw [hD]; exact Nat.floor_le (by positivity)
  have h := dyad_scale_le hj
  rw [max_eq_right hD₁] at h
  exact ((show ((2^j:ℕ):ℝ) ≤ D by exact_mod_cast h).trans hD₂).trans (by linarith)

private theorem dyad_alpha_odd (D j : ℕ) (α : ℕ → ℂ) (n : ℕ) (hn : ¬Odd n) :
    dyadWeight D j α n = 0 :=
  ite_eq_right (fun h : dyadCut D j n => hn h.2.2)

private theorem dyad_beta_odd (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) (v w : ℕ)
    (hn : ¬Odd (v*w)) : dyadPairWeight D₂ D₃ j k β v w = 0 :=
  ite_eq_right (fun h : dyadCut D₂ j v ∧ dyadCut D₃ k w => hn (h.1.2.2.mul h.2.2.2))

private theorem dyad_beta_ne_zero (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) {v w : ℕ}
    (h : dyadPairWeight D₂ D₃ j k β v w ≠ 0) : β v w ≠ 0 := by
  intro hvw
  exact h (by simp [dyadPairWeight,hvw])

private theorem log_loss {X A : ℕ} {C : ℝ} (hX : 1 ≤ log (X:ℝ)) (hC : 0 ≤ C) :
    ((2 + (log 2)⁻¹) * log (X:ℝ))^3 * (C*X/(log (X:ℝ))^(A+4)) ≤
      ((2 + (log 2)⁻¹)^3*C)*X/(log (X:ℝ))^A := by
  have hL : 0 < log (X:ℝ) := by linarith
  rw [pow_add, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (log (X:ℝ))^3 ≤ (log (X:ℝ))^4 :=
    pow_le_pow_right₀ hX (by norm_num)
  calc
    _ = ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^3 := by ring
    _ ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^4 :=
      mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A)
    _ = _ := by ring

theorem wide_high_global (h : WideDyadicHighDistribution) (u : ℝ) (hu : 0 < u) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U : ℕ) (I J : Finset ℕ),
        41697/100000 ≤ t → t ≤ 99999997/200000000 → Sieve.AnalyticShape (tailSlack/2) t q r s → t + q + (tailSlack/2)/100 ≤ 9839/10000 →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → J ⊆ Icc U (2*U) →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
        ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
          (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u ≤ (p : ℝ)) →
          ‖∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
              ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
                α u*β v w*highRect I J (u*v*w) (blockCutoff X (A+4) B)‖ ≤
            C*X/(log (X:ℝ))^A := by
  obtain ⟨C,hC,hev⟩ := h u hu (A+4) B
  let K : ℝ := 2 + (log 2)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^3*C,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, hlog.eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1:ℕ)] with X hbox hL hX
  intro t q r s N U I J ht ht' hshape htq hn hn' hNU hNU' hJ hI α β hα hβ hrough
  let D₁ : ℕ := ⌊(X:ℝ)^q⌋₊
  let D₂ : ℕ := ⌊(X:ℝ)^r⌋₊
  let D₃ : ℕ := ⌊(X:ℝ)^s⌋₊
  let L := blockCutoff X (A+4) B
  let E := fun u v w => highRect I J (u*v*w) L
  let err := C*X/(log (X:ℝ))^(A+4)
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hE : 0 ≤ err := by dsimp [err]; positivity
  obtain ⟨hq,hr,hs⟩ := exponent_limits ht ht' hshape
  have hsum : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u*β v w*E u v w‖ ≤ (dyadIndices D₁).card*(dyadIndices D₂).card*(dyadIndices D₃).card*err := by
    apply norm_sum_dyad_linked_le
    intro i hi j hj k hk
    have hb₁ := dyad_rpow_bound hX' hshape.q_nonneg (rfl : D₁ = _) hi
    have hb₂ := dyad_rpow_bound hX' hshape.r_nonneg (rfl : D₂ = _) hj
    have hb₃ := dyad_rpow_bound hX' hshape.s_nonneg (rfl : D₃ = _) hk
    apply hbox t q r s N U (2^i) (2^j) (2^k) I J
      ht ht' hshape htq hn hn' hNU hNU' hJ hI
      (dyad_scale_pos i) hb₁ (dyad_scale_pos j) hb₂ (dyad_scale_pos k) hb₃
    · exact fun n => (norm_dyadWeight_le D₁ i α n).trans (hα n)
    · exact dyad_alpha_odd D₁ i α
    · exact fun v w => (norm_dyadPairWeight_le D₂ D₃ j k β v w).trans (hβ v w)
    · exact dyad_beta_odd D₂ D₃ j k β
    · exact fun v w hb => hrough v w (dyad_beta_ne_zero D₂ D₃ j k β hb)
  have hcard (D : ℕ) (hD : (D:ℝ) ≤ X) : ((dyadIndices D).card : ℝ) ≤ K*log (X:ℝ) :=
    dyadIndices_card_le_log hX' hL (by linarith)
  have hD₁ := hcard D₁ (floor_rpow_bound hX' hq)
  have hD₂ := hcard D₂ (floor_rpow_bound hX' hr)
  have hD₃ := hcard D₃ (floor_rpow_bound hX' hs)
  refine hsum.trans ((?_ : _ ≤ (K*log (X:ℝ))^3*err).trans (log_loss hL hC.le))
  rw [pow_succ, pow_two]
  gcongr

end Chen1715.Tail

end PartTailHighGlobal
