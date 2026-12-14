import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Bad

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
