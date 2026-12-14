import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneBound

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
