import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispEnvelope
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTSieveRemainder
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS1Final
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispBulkErrors

section PsLibTDispDyadicInputScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadicInput
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset Filter

namespace TwinSwitch.Disp

def blockCutoffPower (A B : ℕ) : ℕ :=
  (2*A + (2^(2*B)+1)) + 2*(2^(B+1)+1)+8

noncomputable def blockCutoff (X A B : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ))^(blockCutoffPower A B)⌋₊

/-- Uniform high-conductor estimate for one box in the three modulus columns. -/
def DyadicHighDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V Q R S : ℕ) (I : Finset ℕ),
      9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape (Sieve.binSlack/2) t q r s →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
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
            α u * β v w * highRect I (Sieve.ordinary U V) (u*v*w) (blockCutoff X A B)‖ ≤
          C * X / (Real.log X)^A

end TwinSwitch.Disp

end PsLibTDispDyadicInputScope

section PsLibTDispS2Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispS2Zero

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable def s2Adjustment (M q r s i : ℕ) : ℂ :=
  s2Zero M q r s i * (1 - s2Scale q r s)

lemma zeroTwo_adjust {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    zeroTwo I T β Q M L - fixedZero2 I T β Q M L =
      s2Functional I T β Q L (s2Adjustment M) := by
  unfold zeroTwo fixedZero2 s2Functional
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro q hq
  rw [← mul_sub,← sum_sub_distrib]
  apply congrArg (_ * ·)
  refine sum_congr rfl ?_
  intro r _
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro s hs
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (S2Good.mod_pos hq)).ne'
  have hφ' : ((q*s).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs))).ne'
  by_cases hc : Nat.Coprime r s
  · rw [ite_eq_left hc]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_left hc]
    field_simp
  · rw [ite_eq_right hc,sub_zero]
    simp only [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_right hc,sub_zero,mul_one]
    ring

lemma S2Good.norm_zero {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (M : ℕ) {q r : ℕ} (hq : q ∈ ETwo.qWindow Q) (hr : r ∈ T) (s i : ℕ) :
    ‖s2Zero M q r s i‖ ≤ 4 * (M : ℝ) / ((Q : ℝ)*R) := by
  have hQ := g.hQ
  have hR := g.hR
  have hq0 := S2Good.mod_pos hq
  have hr0 := g.sec_pos hr
  obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
  rw [s2Zero, norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast,he,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hb)]
  calc
    _ ≤ (M : ℝ) / ((q : ℝ)*r) * 2 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (M : ℝ) * 2 * (2*q*r) := mul_le_mul_of_nonneg_left (g.low_size hq hr) (by positivity)
        _ = _ := by ring

lemma S2Good.scale_sum {I T : Finset ℕ} {Q R L W K : ℕ} (g : S2Good I T Q R L W)
    (hK : ∀ r ∈ T, r.divisors.card ≤ K) {q r : ℕ}
    (hq : q ∈ ETwo.qWindow Q) (hr : r ∈ T) :
    ∑ s ∈ T, ‖1 - s2Scale q r s‖ ≤ (8 : ℝ) * R * K / W := by
  have hw : 1 ≤ W := by have := g.hW; omega
  calc
    _ ≤ ∑ s ∈ T, ((K : ℝ)/W + if ¬ Nat.Coprime r s then (1 : ℝ) else 0) :=
      sum_le_sum fun s hs => norm_s2Scale_err (S2Good.mod_pos hq) (g.sec_pos hs) hw
        (hK s hs) (g.secondary s hs).2.2
    _ = (T.card : ℝ) * ((K : ℝ)/W) + ((T.filter (fun s => ¬Nat.Coprime r s)).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ 4 * (R : ℝ) * ((K : ℝ)/W) + (K : ℝ) * (4*R/W) :=
      (add_le_add) (mul_le_mul_of_nonneg_right g.card_T (by positivity))
        (g.nonunit (g.sec_pos hr) (hK r hr))
    _ = _ := by ring

lemma s2Adjustment_bound {I T : Finset ℕ} {Q R L W K : ℕ}
    (g : S2Good I T Q R L W)
    (hK : ∀ r ∈ T, r.divisors.card ≤ K) (M : ℕ) :
    s2Norm I T Q (s2Adjustment M) ≤
      384 * (M : ℝ) * R * I.card * K / W := by
  let V := (I.card : ℝ) * (4 * (M : ℝ) / ((Q : ℝ)*R)) * (8 * (R : ℝ)*K/W)
  have hV : 0 ≤ V := by unfold V; positivity
  have hQ := g.hQ
  have hR := g.hR
  calc
    _ ≤ ∑ _q ∈ ETwo.qWindow Q, ∑ _r ∈ T, V := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      calc
        _ ≤ ∑ s ∈ T, (I.card : ℝ) * (4 * (M : ℝ)/((Q : ℝ)*R)) *
              ‖1 - s2Scale q r s‖ := by
          refine sum_le_sum ?_
          intro s hs
          calc
            _ ≤ ∑ _i ∈ I, 4*(M : ℝ)/((Q : ℝ)*R)*‖1 - s2Scale q r s‖ := by
              refine sum_le_sum ?_
              intro i _
              rw [s2Adjustment,norm_mul]
              exact mul_le_mul_of_nonneg_right (g.norm_zero M hq hr s i) (norm_nonneg _)
            _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
        _ ≤ V := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (g.scale_sum hK hq hr) (by positivity)
    _ = ((ETwo.qWindow Q).card : ℝ) * (T.card * V) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * V) := by
      have h₁ := s2_card_q Q
      have h₂ := g.card_T
      gcongr
    _ = _ := by
      unfold V
      field_simp
      ring

end TwinSwitch.Disp

end PartDispS2Zero

section PartDispS2

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

private lemma s2_bound_algebra {B Y I L C K M Q R W F : ℝ}
    (hY : 0 ≤ Y) (hI : 0 ≤ I) (hC : 0 ≤ C) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hR : 0 < R) (hW : 0 < W) (hF : 0 ≤ F) :
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K/W) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) ≤
      (792+96*C)*B^2*Y*I^2*L^2*(M/Q*K^3/W + R*F) := by
  have hk : K ≤ K^3 := (pow_one K).symm.le.trans (pow_le_pow_right₀ hK (by norm_num))
  calc
    _ ≤ B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K^3/W) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) := by gcongr
    _ = B^2*Y*I^2*L^2*(792*(M/Q*K^3/W) + 96*C*(R*F)) := by
      field_simp
      ring
    _ ≤ B^2*Y*I^2*L^2*((792+96*C)*(M/Q*K^3/W) + (792+96*C)*(R*F)) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by norm_num)
    _ = _ := by ring

/-- The mixed sum with the same coprime zero mode as the two square sums.
The errors account for shared prime factors and for truncation of the Fourier sum. -/
theorem mixedTwo_bound (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, S2Good I T Q R L W →
    ∀ (β : ℕ → ℂ) (M N H K : ℕ) (B Y : ℝ), 1 ≤ M → 1 ≤ K → 0 ≤ B → 0 ≤ Y →
    (∀ i ∈ I, i ≤ N) → (∀ r ∈ T, ‖β r‖ ≤ B) →
    (∀ n ≤ max (3*M*N) (12*Q*R), n.divisors.card ≤ K) →
    (∀ q ∈ ETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) →
    ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0)‖ ≤
      C * B^2 * Y * (I.card : ℝ)^2 * (L : ℝ)^2 *
         ((M : ℝ)/Q * (K : ℝ)^3/W + R * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,ht⟩ := s2TailBound P
  refine ⟨792+96*C, by positivity, ?_⟩
  intro I T Q R L W g β M N H K B Y hm hk hb hy hi hβ hK hφ
  have hKr : ∀ r ∈ T, r.divisors.card ≤ K := by
    intro r hr
    have hQ := g.hQ
    exact hK r (((mem_Icc.mp (g.secondary r hr).1).2.trans
      (Nat.mul_le_mul_right R (show 4 ≤ 12*Q by omega))).trans (le_max_right _ _))
  have hV (V : ℕ → ℕ → ℕ → ℕ → ℂ) {A : ℝ} (h : s2Norm I T Q V ≤ A) :
      ‖s2Functional I T β Q L V‖ ≤ B^2 * (2*I.card*(L : ℝ)^2*Y/((Q : ℝ)*R))*A :=
    (s2Functional_bound g β hb hy hβ hφ V).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have ha := hV _ (s2Adjustment_bound g hKr M)
  have hd := hV _ (ht g M H hm)
  have he := hV _ (s2Bad_bound g M N K hi (fun n hn => hK n (hn.trans (le_max_left _ _))))
  have hmix : mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0) =
      s2Functional I T β Q L (s2Adjustment M) + s2Functional I T β Q L (s2Tail M H) -
        s2Functional I T β Q L (s2Bad M) := by
    rw [mixedTwo_identity g β M H, ← zeroTwo_adjust g β M]
    ring
  rw [hmix]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ha hd)) he).trans ?_)
  exact s2_bound_algebra hy (by positivity) hC.le (by exact_mod_cast hk) (by positivity)
    (by exact_mod_cast g.hQ) (by exact_mod_cast g.hR)
    (by exact_mod_cast (Nat.zero_le L).trans_lt g.hW) (by unfold s2Remainder; positivity)

end TwinSwitch.Disp

end PartDispS2

end PsLibTDispS2Scope

section PsLibTDispCutoffBudgetScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispCutoffBudget
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Filter

namespace TwinSwitch.Disp

theorem eventually_cutoff_rough (C : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ ⌊(Real.log x)^C⌋₊ ∧ ⌊(Real.log x)^C⌋₊ < dispW x u ∧
      (⌊(Real.log x)^C⌋₊:ℝ) ≤ (Real.log x)^C := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le 2 C 0 hu] with x hx hl h
  have hx0 := zero_lt_one.trans hx
  have hc : 1 ≤ (Real.log x)^C := one_le_pow₀ hl
  have hf := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hc),?_,hf⟩
  rw [Real.rpow_natCast, neg_zero, Real.rpow_zero, Real.rpow_neg hx0.le,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at h
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith only [hc,hf,h]

/-- Absorb logarithmic and low-conductor factors into an arbitrary
logarithmic saving while retaining a fixed power of x as input. -/
theorem eventually_normalize_block_error (C J A : ℕ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      K*(1+Real.log x)^J*(⌊(Real.log x)^C⌋₊:ℝ)^J*x^(-δ) ≤ 1/(Real.log x)^A := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le (|K| *2^J) (↑(J+C*J:ℕ)) A hδ] with x hx hl h
  have h₁ : 1 + Real.log x ≤ 2*Real.log x := by linarith only [hl]
  have h₂ := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  have h₃ := le_abs_self K
  rw [Real.rpow_natCast, Real.rpow_neg (by positivity : 0 ≤ Real.log x), Real.rpow_natCast] at h
  calc
    _ ≤ |K| *(2*Real.log x)^J*((Real.log x)^C)^J*x^(-δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h₂ J) (by positivity) (by positivity)
      exact mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₁ J) (by positivity) (by positivity)
    _ = |K| *2^J*(Real.log x)^(J+C*J)*x^(-δ) := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by simpa only [one_div] using h

lemma ScaleBounds.q_log {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hl : 1 ≤ Real.log x) :
    1 + Real.log (2*(Q:ℝ)) ≤ 3*Real.log x := by
  have hQ := sc.eTwo.hq
  have hq : 2*(Q:ℝ) ≤ x :=
    (show 2*(Q:ℝ) ≤ N by exact_mod_cast (show 2*Q ≤ N by have := sc.q_lt; omega)).trans
      sc.eTwo.hnhi
  linarith only [hl,Real.log_le_log (by positivity) hq]

end TwinSwitch.Disp

end PsLibTDispCutoffBudgetScope

section PsLibTDispS2PowerScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Power
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispS2Scale

open Finset SwitchSqrt
open scoped Classical

namespace TwinSwitch.Disp

private lemma s2_scaled_tail {x Y M Q D A : ℝ} {P : ℕ}
    (hQ : 0 < Q) (hQM : Q ≤ M) (hD' : 16*D^2 ≤ x)
    (hA : 0 ≤ A) (hAY : A ≤ 12/Y) :
    D * (12*Q*D/M * A^P) ≤ M/Q * (x * (12/Y)^P) := by
  have hm := hQ.trans_le hQM
  have h₁ : Q/M ≤ 1 := (div_le_one hm).mpr hQM
  have h₂ : 1 ≤ M/Q := (one_le_div hQ).mpr hQM
  have hx : 0 ≤ x := le_trans (by positivity) hD'
  calc
    _ = 12*D^2 * (Q/M) * A^P := by ring
    _ ≤ 12*D^2 * 1 * (12/Y)^P := by gcongr
    _ ≤ 1 * (x * (12/Y)^P) := by
      rw [mul_one,one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hD',sq_nonneg D])
        (pow_nonneg (hA.trans hAY) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx (pow_nonneg (hA.trans hAY) _))

private lemma s2_uniform_totient {q s : ℕ} {x : ℝ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hq' : (q:ℝ) ≤ x) (hs' : (s:ℝ) ≤ x) :
    (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2 * (2*(1+Real.log x)) := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast hq
  have h₂ : (0:ℝ) < s := by exact_mod_cast hs
  rw [← Nat.cast_mul]
  refine (div_totient_le_two_log_add_one (q*s) (Nat.mul_pos hq hs)).trans ?_
  rw [Nat.cast_mul,Real.log_mul h₁.ne' h₂.ne']
  linarith [Real.log_le_log h₁ hq',Real.log_le_log h₂ hs']

/-- Mixed dispersion at the common scale. The factor in front of the Poisson
tail is at most x because Q ≤ M and 16(RS)² ≤ x. -/
theorem mixedTwo_normalized (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin Y B : ℝ} {M N Q R S L W K : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → L < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ K) → 0 ≤ B → (∀ t ∈ T, ‖β t‖ ≤ B) →
      ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
        (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0)‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * B^2 * (2*(1+Real.log x)) * (L:ℝ)^2 *
          ((K:ℝ)^3/W + x*(12/Y)^P) := by
  obtain ⟨C,hC,h⟩ := mixedTwo_bound P
  refine ⟨2*C,by positivity,?_⟩
  intro x margin Y B M N Q R S L W K I T β sc hW hK hi hT hr hτ hB hβ
  have g : S2Good I T Q (R*S) L W := by
    refine ⟨sc.eTwo.hq,sc.eTwo.tpos,hW,?_,?_⟩
    · intro i h
      exact ⟨(hi i h).1, sc.q_lt.trans (hi i h).2.1, sc.rs_lt.trans (hi i h).2.1⟩
    · intro s h
      obtain ⟨hs,hs'⟩ := mem_filter.mp (hT h)
      exact ⟨hs,hs',hr s h⟩
  have hNM : N ≤ M := by
    have hy : 1 ≤ 768*Y := by linarith [sc.eTwo.hy]
    exact_mod_cast (show (N:ℝ) ≤ M by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg N)).trans sc.eTwo.hgap)
  have hdiv (n : ℕ) (hn : n ≤ max (3*M*(2*N)) (12*Q*(R*S))) : n.divisors.card ≤ K := by
    apply hτ n
    refine hn.trans (max_le (by ring_nf; exact le_rfl) ?_)
    calc
      _ = 3*Q * (4*(R*S)) := by ring
      _ ≤ M*N := Nat.mul_le_mul (sc.q_lt.le.trans hNM) sc.rs_lt.le
      _ ≤ _ := Nat.mul_le_mul_right N (by omega)
  have hx : 1 ≤ x := (show 1 ≤ (N:ℝ) by exact_mod_cast sc.eTwo.hn.le).trans sc.eTwo.hnhi
  have hlog := Real.log_nonneg hx
  have hφ (q : ℕ) (hq : q ∈ ETwo.qWindow Q) (s : ℕ) (hs : s ∈ T) :
      (q:ℝ)*s / ((q*s).totient:ℝ) ≤ 2*(2*(1+Real.log x)) := by
    exact s2_uniform_totient (S2Good.mod_pos hq) (g.sec_pos hs)
      ((Nat.cast_le.mpr ((mem_Icc.mp (mem_filter.mp hq).1).2.trans sc.q_lt.le)).trans sc.eTwo.hnhi)
      ((Nat.cast_le.mpr ((mem_Icc.mp (g.secondary s hs).1).2.trans sc.rs_lt.le)).trans sc.eTwo.hnhi)
  have hcard : (I.card:ℝ) ≤ N := by
    have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    exact_mod_cast (card_le_card hi').trans
      (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)
  have htail : ((R*S:ℕ):ℝ) * s2Remainder P Q (R*S) M (truncationOne Y M Q R S) ≤
      (M:ℝ)/Q * (x * (12/Y)^P) := by
    exact s2_scaled_tail (by exact_mod_cast sc.eTwo.hq)
      (Nat.cast_le.mpr (sc.eTwo.hqn.trans hNM)) sc.eTwo.hthi (by positivity) sc.poissonOne
  refine (h g β M (2*N) (truncationOne Y M Q R S) K B (2*(2*(1+Real.log x)))
    sc.eTwo.hm hK hB (by positivity) (fun i h => (hi i h).2.2) hβ hdiv hφ).trans ?_
  calc
    _ ≤ C*B^2*(2*(2*(1+Real.log x)))*(N:ℝ)^2*(L:ℝ)^2*
        ((M:ℝ)/Q*(K:ℝ)^3/W + (M:ℝ)/Q*(x*(12/Y)^P)) := by
      have hn : 0 ≤ s2Remainder P Q (R*S) M (truncationOne Y M Q R S) := by
        unfold s2Remainder
        positivity
      gcongr
    _ = _ := by ring

end TwinSwitch.Disp

end PartDispS2Scale

section PartDispS2Power

open Finset
open scoped Classical

namespace TwinSwitch.Disp

private lemma s2_log_bound {x m Y : ℝ} {M N Q R S : ℕ} (L : ℕ)
    (hx : 1 ≤ x) (sc : ScaleBounds x m Y M N Q R S) :
    firstFrequencyLogFactor Q N (R*S) L ≤ 8*(1+Real.log x)^4*(L:ℝ)^2 := by
  have hq : (1:ℝ) ≤ ((3*Q:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*Q from Nat.mul_pos (by norm_num) sc.eTwo.hq)
  have ht : (1:ℝ) ≤ ((4*(R*S):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*(R*S) from Nat.mul_pos (by norm_num) sc.eTwo.tpos)
  have hn : (1:ℝ) ≤ ((2*N:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*N from Nat.mul_pos (by norm_num) sc.eTwo.hn.le)
  have hq₁ := Real.log_nonneg hq
  have ht₁ := Real.log_nonneg ht
  have hn₁ := Real.log_nonneg hn
  have hx₁ := Real.log_nonneg hx
  have hq₂ := Real.log_le_log (zero_lt_one.trans_le hq)
    ((Nat.cast_le.mpr sc.q_lt.le).trans sc.eTwo.hnhi)
  have ht₂ := Real.log_le_log (zero_lt_one.trans_le ht) sc.eTwo.tbound
  have hn₂ : Real.log ((2*N:ℕ):ℝ) ≤ 1+Real.log x := by
    refine (Real.log_le_log (zero_lt_one.trans_le hn)
      (show ((2*N:ℕ):ℝ) ≤ 2*x by push_cast; gcongr; exact sc.eTwo.hnhi)).trans ?_
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    linarith [Real.log_two_lt_d9]
  unfold firstFrequencyLogFactor totientHarmonicBound
  calc
    _ ≤ (L:ℝ)^2*(2*(1+Real.log x))*(2*(1+Real.log x)*(Real.log x+1))*(2*(1+Real.log x)) := by
      gcongr <;> linarith
    _ = _ := by ring

private lemma s2_shift_saving {x m : ℝ}
    (hx : 1 ≤ x) (hm : m ≤ 1) :
    (dispY x m)^2*x^(-(1/20):ℝ) ≤ x^(-(m/40)) := by
  have hx₀ := zero_lt_one.trans_le hx
  unfold dispY
  rw [sq,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

private lemma s2_first_power {A C K Y E Z J F G D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hE' : E ≤ 3*Z) (hY : Y^2*Z ≤ F) (hF : K^10*F ≤ D) (hG : G ≤ 8*J) :
    K^2 * (A * (C * (K^2)^2 * Y^2 * E * G)) ≤ A * (24*C) * J * D := by
  have hZ : 0 ≤ Z := by linarith only [hE,hE']
  have hY' : K^6*(Y^2*Z) ≤ D := by
    refine le_trans ?_ hF
    exact mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hY (by positivity) (by positivity)
  calc
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * E * (8*J))) := by gcongr
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * (3*Z) * (8*J))) := by gcongr
    _ = A * (24*C) * J * (K^6*(Y^2*Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)

private lemma s2_residual_power {P : ℕ} {A C K x W Y J L D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 1 ≤ K) (hx : 1 ≤ x) (hW : 0 ≤ W)
    (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (hr : K^10/W ≤ D) (hp : x^10*K^10*(48/Y)^P ≤ D) :
    K^2 * (A*C*(K^2)^2*(2*J)*L^2*(K^3/W + x*(12/Y)^P)) ≤
      A*(4*C)*(J^4*L^2)*D := by
  have hr' : K^9/W ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hW).trans hr
  have hp' : x*K^6*(12/Y)^P ≤ D := by
    refine le_trans ?_ hp
    have hx' : x ≤ x^10 := (pow_one x).symm.le.trans (pow_le_pow_right₀ hx (by norm_num))
    gcongr <;> norm_num
  have hj : J ≤ J^4 := (pow_one J).symm.le.trans (pow_le_pow_right₀ hJ (by norm_num))
  calc
    _ = A*(2*C)*(J*L^2)*(K^9/W + x*K^6*(12/Y)^P) := by ring
    _ ≤ A*(2*C)*(J^4*L^2)*(D+D) := by gcongr
    _ = _ := by ring

/-- The mixed term with its first frequency included in the power saving.
The two outer powers of the divisor cap pay for the first Cauchy estimate. -/
theorem mixedTwo_power (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      margin ≤ 1 → x/3 ≤ (N:ℝ)*M → L < dispW x u →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) → T ⊆ bulkT R S →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → dispW x u ≤ p) →
      (∀ n ≤ 6*M*N, n.divisors.card ≤ dispK x margin u) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 * ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*(1+Real.log x)^4*(L:ℝ)^2*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h₂⟩ := mixedTwo_normalized P
  obtain ⟨E,hE,h₁⟩ := norm_firstFrequency_scaled_le
  refine ⟨4*C+24*E,by positivity,?_⟩
  intro x margin u M N Q R S L I T β sc pb hm hn hW hi hT hr hτ hβ
  let K := (dispK x margin u:ℝ)
  let Y := dispY x margin
  let A := (M:ℝ)*(N:ℝ)^2/Q
  let J := (1+Real.log x)^4*(L:ℝ)^2
  let D := x^(-dispDelta margin u)
  let F := (M:ℂ)*firstFrequency I T β Q M (truncationOne Y M Q R S) L 0
  have hK : 1 ≤ K := by unfold K; exact_mod_cast pb.k_ge
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hx := pb.x_ge
  have hlog := Real.log_nonneg hx
  have hL : 1 ≤ 1+Real.log x := le_add_of_nonneg_right hlog
  have hR : K^2 * ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F)‖ ≤
      A*(4*C)*J*D := by
    have hh := h₂ sc hW pb.k_ge hi hT hr hτ (by positivity) hβ
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg K)).trans
      (s2_residual_power hA hC.le hK hx (Nat.cast_nonneg _) pb.y_ge hL pb.rough pb.poisson)
  have hF : K^2 * ‖F‖ ≤ A*(24*E)*J*D := by
    have hh := h₁ x margin Y (K^2) 0 M N Q R S L I T β sc pb.y_ge sc.eTwo.hm sc.eTwo.hq
      sc.eTwo.hr sc.eTwo.hs (by positivity) (by simp)
      (fun i h => mem_filter.mpr ⟨mem_Ioc.mpr (hi i h).2,(hi i h).1⟩)
      (fun _ h => (mem_filter.mp (hT h)).1) hβ
    have hs := scale_eOne_saving (zero_lt_one.trans_le hx) sc.eTwo.hn.le sc.eTwo.hm hn sc
    have hj : firstFrequencyLogFactor Q N (R*S) L ≤ 8*J := by
      unfold J
      refine (s2_log_bound L hx sc).trans (le_of_eq ?_)
      ring
    unfold F
    rw [norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
      (sq_nonneg K)).trans ?_
    refine le_trans (le_of_eq ?_) (s2_first_power hA hE.le hK (by positivity) hJ
      hs (s2_shift_saving hx hm) pb.spectrum hj)
    unfold A Y
    ring
  have he : mixedTwo I T β Q M L - fixedZero2 I T β Q M L =
      mixedTwo I T β Q M L - (fixedZero2 I T β Q M L + F) + F := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg K)).trans ?_
  rw [mul_add]
  refine (add_le_add hR hF).trans (le_of_eq ?_)
  unfold A J D
  ring

end TwinSwitch.Disp

end PartDispS2Power

end PsLibTDispS2PowerScope

section PsLibTDispBulkFinalScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkFinal
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma three_add {u v w z : ℂ} {A B C : ℝ}
    (ha : ‖u-v‖ ≤ A) (hb : ‖v-w‖ ≤ B) (hc : ‖z-w‖ ≤ C) :
    ‖u-z‖ ≤ A+B+C := by
  rw [show u-z = ((u-v)+(v-w))-(z-w) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

private lemma three_combine {A D a b C : ℝ} (hA : 0 ≤ A) (h : a ≤ b) :
    A*(24*D) + A*(a+C) + A*(384*D) ≤ A*(b+C+408*D) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left h C) (408*D)) hA)
  ring

/-- S3 relative to the dispersion scale. The three errors are the nonzero
frequency, the Poisson truncation, and the omitted pairs including the diagonal. -/
theorem smoothThree_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y B : ℝ} {M N Q R S W K : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 3 ≤ N → 0 < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ t ∈ bulkT R S, t ∉ T → splitWeight R S w t = 0) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ t ∈ bulkT R S, t.divisors.card ≤ K) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K) →
      0 ≤ B → (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2 * (x^(-(margin/40)) +
          C*(K:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P +
          408*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  obtain ⟨C,hC,h⟩ := bulk3_le hspec P
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hbulk
  intro margin Y B M N Q R S W K I T w sc hn hW hK hi hT hz hrough hd hτ hB hw
  have b : BulkRange I N Q R S :=
    ⟨fun i h => mem_Icc.mpr ⟨(hi i h).2.1.le,(hi i h).2.2⟩,fun i h => (hi i h).1,
      sc.q_lt, sc.rs_lt, sc.eTwo.tpos⟩
  have hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((truncationTwo Y M Q R S + 1:ℕ):ℝ)*M := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ (by exact_mod_cast sc.eTwo.hm : (0:ℝ) < M)).mp
      (Nat.lt_floor_add_one _)
  have hd' (t : ℕ) (ht : t ∈ bulkT R S) : (t.divisors.card:ℝ) ≤ K :=
    Nat.cast_le.mpr (hd t ht)
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ K*B :=
    (norm_splitWeight_le w sc.eTwo.hs (b.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1)
      hB hw).trans (mul_le_mul_of_nonneg_right (hd' _ ht) hB)
  have h₁ := three_exception_le b hn sc.eTwo.hq hW hK hT hz hrough hd hτ hB hb
  have h₂ := hbulk b sc.eTwo le_rfl hcut (Nat.cast_nonneg K) hB hd' hw
  have h₃ := three_diagonal_le (M := M) (W := W) b sc.eTwo.hn.le sc.eTwo.hq hK hB hb
  refine (three_add h₁ h₂ h₃).trans ?_
  rw [mul_assoc 24, mul_assoc 384, mul_assoc 408]
  exact three_combine (by positivity) sc.saving

end TwinSwitch.Disp

end PsLibTDispBulkFinalScope

section PsLibTDispBulkPowerScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkPower
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma three_polynomial {x margin u : ℝ} {M N Q R S : ℕ} (hx : 1 ≤ x)
    (sc : ScaleBounds x margin u M N Q R S) :
    (Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 ≤ x^10 := by
  have hm : 1 ≤ (M:ℝ)^2 := one_le_pow₀ (by exact_mod_cast sc.eTwo.hm)
  have hq : (Q:ℝ) ≤ x := (Nat.cast_le.mpr sc.eTwo.hqn).trans sc.eTwo.hnhi
  have ht : ((R*S:ℕ):ℝ) ≤ x :=
    le_trans (Nat.cast_le.mpr (show R*S ≤ 4*(R*S) by omega)) sc.eTwo.tbound
  calc
    _ ≤ (Q:ℝ)^3*((R*S:ℕ):ℝ)^4 := div_le_self (by positivity) hm
    _ ≤ x^3*x^4 := by gcongr
    _ = x^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

private lemma three_power {A C K L E R V W D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (he : K^10*E ≤ D) (hr : L*K^10*R ≤ D)
    (hv : K^10*V ≤ D) (hw : K^10/W ≤ D) :
    K^2 * (A*K^2*(E + C*K^2*L*R + 408*K^6*(V+1/W))) ≤ A*(817+C)*D := by
  have he' : K^4*E ≤ D :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num : 4 ≤ (10:ℕ))) hE).trans he
  have hr' : L*K^6*R ≤ D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by norm_num : 6 ≤ (10:ℕ))) hL) hR).trans hr
  calc
    _ = A*(K^4*E + C*(L*K^6*R) + 408*(K^10*V + K^10/W)) := by ring
    _ ≤ A*(D + C*D + 408*(D+D)) := by gcongr
    _ = _ := by ring

/-- Allow two additional powers of the divisor cap for the outer column in
the first Cauchy estimate. The inner two-factor weight has modulus at most K. -/
theorem smoothThree_power (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin u q t : ℝ} {M N Q R S : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q → 3 ≤ N →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ b ∈ bulkT R S, b ∉ T → splitWeight R S w b = 0) →
      (∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → dispW x u ≤ p) →
      (∀ b ∈ bulkT R S, b.divisors.card ≤ dispK x margin u) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ dispK x margin u) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ dispK x margin u) →
      (dispK x margin u:ℝ)^2 *
        ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := smoothThree_le hspec P
  refine ⟨817+C,by positivity,?_⟩
  filter_upwards [h] with x hh
  intro margin u q t M N Q R S I T w sc pb hqt hn hq hN hi hT hz hrough hd hτ hw
  have hx := pb.x_ge
  have hy := pb.y_ge
  have hk : 1 ≤ (dispK x margin u:ℝ) := by exact_mod_cast pb.k_ge
  have h₃ := hh sc hN pb.w_ge pb.k_ge hi hT hz hrough hd hτ (by positivity) hw
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  rw [show C*(dispK x margin u:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 =
    C*(dispK x margin u:ℝ)^2*((Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2) by ring]
  refine three_power (by positivity) hC.le hk (by positivity) (by positivity) (by positivity)
    pb.spectrum ?_ (pb.short hqt hn hq) pb.rough
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (three_polynomial hx sc) (by positivity)) (by positivity)).trans pb.poisson

end TwinSwitch.Disp

end PsLibTDispBulkPowerScope

section PsLibTDispDyadicScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadic
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset Filter BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

private lemma on_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

/-- High-conductor Type II estimate for the three dyadic modulus columns. -/
theorem dyadicHighDistribution (hspec : ETwo.SpectralInput) : DyadicHighDistribution := by
  intro u hu A B
  let margin := Sieve.binSlack/2
  let D := blockErrorPower A B
  let Ccut := blockCutoffPower A B
  have hm : 0 < margin := by norm_num [margin, Sieve.binSlack]
  have hm₁ : margin ≤ 1 := by norm_num [margin, Sieve.binSlack]
  have hm₀ : (1/10^8 : ℝ) ≤ margin := by norm_num [margin, Sieve.binSlack]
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
  have hn₃ := on_nat ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).eventually
    (eventually_ge_atTop (6 : ℝ)))
  have hsmall₂ := on_nat (eventually_normalize_block_error Ccut 4 D C₂ hδ)
  have hsmall₃ := on_nat (eventually_normalize_block_error Ccut 0 D C₃ hδ)
  have hmain := on_nat (main_power D B Ccut (by simp [D, Ccut, blockErrorPower, blockCutoffPower]))
  obtain ⟨C₁,hC₁,hOne⟩ := firstOne_power
  have hsmall₁ := on_nat (eventually_normalize_block_error Ccut 6 D C₁ hδ)
  refine ⟨blockConstant B, blockConstant_pos B, ?_⟩
  filter_upwards [scales margin hm₀, hPB, hD₁, hDB, hDB', hcut, hln, hn₃,
    hsmall₁, hsmall₂, hsmall₃, hmain, on_nat hThree, eventually_ge_atTop (16 : ℕ)]
    with X hsc pb hτ hτB hτB' hcut' hlog hNlo hep₁ hep₂ hep₃ hv h3 hX
  intro t q r s N U V Q R S I ht₁ ht₂ hshape hN₁ hN₂ hNU₁ hNU₂ hUV hV hi hQ hQ' hR hR' hS hS' a w ha hao hw hwo hwr
  let L : ℕ := blockCutoff X A B
  let K : ℕ := dispK (X : ℝ) margin u
  let W : ℕ := dispW (X : ℝ) u
  let T := (bulkT R S).filter (roughModulus W)
  let β := ETwo.splitWeight R S w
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
  have sc := hsc ht₁ ht₂ hshape hU (by omega : 1 ≤ N) hQ hR hS hN₁ hN₂ hNMlo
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
  have hqI (q' : ℕ) (hq' : q' ∈ ETwo.qWindow Q) (i : ℕ) (hi' : i ∈ I) : i.Coprime q' := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
    exact (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq₁ ((hq₂.trans_lt sc.q_lt).trans (hi i hi').2.1))
  have hJ : Sieve.ordinary U V ⊆ Icc U (2*U) := by
    intro j hj
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Icc.mpr ⟨hh.1.le, by omega⟩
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
  rw [← highBlock_fold I (Sieve.ordinary U V) a w Q R S L T hT hz
    (fun q' _ hqo => hao q' hqo) (fun v _ w' _ h => hwo v w' h)]
  exact highBlock_envelope I (Sieve.ordinary U V) T a β A B hQ hU hL hJ hT hTpos hz hqI ha
    (zero_lt_one.trans_le hlog) (sc.q_log hlog) (hNMhi.trans (by linarith))
    h₁ h₂ h₃ hVmain

end
end TwinSwitch.Disp

end PsLibTDispDyadicScope
