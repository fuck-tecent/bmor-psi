import Conjectures.TwinPrimes.RefinedChenCount1715218.PascadiPack076
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartPascalCutoff

open Filter Finset Real SwitchSqrt ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.Pascadi

noncomputable section

private theorem kernel_cutoff_sum (M q i j t u b : ℕ) :
    pairKernel M (freqs (2*(2^b))) (cutoffWeight (2^b)) q i j t u =
      ∑ k ∈ range (b+1), pairKernel M (freqs (2*(2^k))) (freqCut (2^k)) q i j t u := by
  unfold pairKernel
  let D : ℝ := (q:ℝ)*t*u
  let F (h : ℤ) : ℂ := bumpHat ((h:ℝ)*M/D) * eC ((h:ℝ)*(3*(M:ℝ))/D)/(D:ℂ)
  have he (k : ℕ) (hk : k ∈ range (b+1)) :
      (∑ h ∈ freqs (2*(2^k)), freqCut (2^k) h * F h * jointPhase q t u i j h) =
      ∑ h ∈ freqs (2*(2^b)), freqCut (2^k) h * F h * jointPhase q t u i j h := by
    apply sum_subset (freqs_subset (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ (mem_range.mp hk)))))
    intro h hh hn
    have h' := freq_abs_gt (mem_erase.mp hh).1 hn
    have hp : (0:ℝ) < (2^k : ℕ) := by positivity
    have hh' : (2:ℝ) ≤ |(h:ℝ)/(2^k:ℕ)| := by
      rw [abs_div,abs_of_pos hp]
      apply (le_div_iff₀ hp).mpr
      exact_mod_cast h'.le
    exact mul_eq_zero_of_left (mul_eq_zero_of_left (congrArg Complex.ofReal (dyadPhi_zero_large hh')) _) _
  change (∑ h ∈ freqs (2*(2^b)), cutoffWeight (2^b) h * F h * jointPhase q t u i j h) =
    ∑ k ∈ range (b+1), ∑ h ∈ freqs (2*(2^k)), freqCut (2^k) h * F h * jointPhase q t u i j h
  rw [sum_congr rfl he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [cutoffWeight_eq_sum b (mem_erase.mp hh).1]
  simp only [sum_mul]

theorem rawCut_cutoff_sum (α β : ℕ → ℂ) (M N Q R S b : ℕ) :
    rawCut α β M N Q R S (freqs (2*(2^b))) (cutoffWeight (2^b)) =
      ∑ k ∈ range (b+1), rawCut α β M N Q R S (freqs (2*(2^k))) (freqCut (2^k)) := by
  unfold rawCut
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases hp : pairCond q i j
  · simp only [ite_eq_left hp,← mul_sum]
    congr 1
    unfold pairSum
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    by_cases hh : t.Coprime u ∧ i.Coprime t ∧ j.Coprime u
    · simp only [ite_eq_left hh,← mul_sum]
      rw [kernel_cutoff_sum]
    · simp [hh]
  · simp [hp]

private theorem eventually_log_spend (C : ℝ) (hC : 0 ≤ C) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, C*(1+log x)*x^(-γ) ≤ 1 := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_power_log_le (2*C) 1 0 hγ,eventually_ge_atTop (0:ℝ)] with x hx h hx₀
  rw [rpow_one,neg_zero,rpow_zero] at h
  exact (show C*(1+log x)*x^(-γ) ≤ 2*C*log x*x^(-γ) from by
    have hs : 1+log x ≤ 2*log x := by linarith only [hx]
    calc
      _ ≤ C*(2*log x)*x^(-γ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hC) (rpow_nonneg hx₀ _)
      _ = _ := by ring).trans h

theorem eventually_rawCut_power (P : ℕ) {margin u : ℝ}
    (hm₀ : (1/10^8:ℝ) ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {t q r s : ℝ} {M N Q R S j K : ℕ} {α ρ σ : ℕ → ℂ},
        28/100 ≤ t → t ≤ 44/100 → ChenTriangle.TripleShape margin t q r s →
        x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/(log x)^P ≤ 4*(N:ℝ)*M → (N:ℝ)*M ≤ x →
        (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
        x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
        3 ≤ M → 3 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
        (2:ℝ)^j ≤ 2*x^(margin/200)*baseModulus Q R S/M →
        1 ≤ K → (K:ℝ)^10*x^(-(margin/40)) ≤ x^(-dispDelta margin u) →
        (∀ i ∈ Icc N (2*N), ‖α i‖ ≤ K) →
        (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ K) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ K) →
        (∀ r, ¬ Odd r → ρ r = 0) → (∀ s, ¬ Odd s → σ s = 0) →
        (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
        ‖rawCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S
          (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤ C*((N:ℝ)^2/Q)*x^(-(margin/80)) := by
  obtain ⟨C,hC,hBand⟩ := eventually_rawBand_power hm₀ hm₁ hu
  have hm : 0 < margin := (by norm_num : (0:ℝ)<1/10^8).trans_le hm₀
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let L := 1+7/log 2
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hBand,eventually_ge_atTop (64:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le 8 (P:ℝ) 0 (show 0 < margin/200 by positivity),
    eventually_log_spend L hL (show 0 < margin/80 by positivity)] with x hBand hx hlog hPow hSpend
  intro t q r s M N Q R S j K α ρ σ ht ht' hshape hNlo hNhi hNMl hNMu hQ' hR' hS' hLarge
    hM hN hQ hR hS hj hK hKpow hα hρ hσ hoρ hoσ hDiv
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  let Ma := ⌈x/(N:ℝ)⌉₊
  have hMle : M ≤ Ma := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact ((le_div_iff₀ hNp).mpr (by linarith only [hNMu])).trans (Nat.le_ceil _)
  have hNL : x ≤ (N:ℝ)*Ma := by
    have h := (div_le_iff₀ hNp).mp (Nat.le_ceil (x/(N:ℝ)))
    linarith only [h,show (Ma:ℝ)*N = (N:ℝ)*Ma by ring]
  have hNx : (N:ℝ) ≤ x := by
    exact (le_mul_of_one_le_right hNp.le (by exact_mod_cast (show 1 ≤ M by omega))).trans hNMu
  have hNU : (N:ℝ)*Ma ≤ 2*x := by
    have hCeil : (Ma:ℝ) ≤ x/(N:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h := mul_le_mul_of_nonneg_left hCeil hNp.le
    rw [mul_add,mul_div_cancel₀ _ hNp.ne',mul_one] at h
    linarith only [h,hNx]
  have hMratio : (Ma:ℝ) ≤ (M:ℝ)*x^(margin/200) := by
    rw [rpow_natCast,neg_zero,rpow_zero] at hPow
    have hExp : 8*(log x)^P ≤ x^(margin/200) := by
      rw [rpow_neg hx₀.le] at hPow
      have he : 8*(log x)^P/x^(margin/200) ≤ 1 := by
        simpa only [div_eq_mul_inv] using hPow
      simpa only [one_mul] using (div_le_iff₀ (rpow_pos_of_pos hx₀ _)).mp he
    have hNM := (div_le_iff₀ (pow_pos (by linarith only [hlog]) _)).mp hNMl
    have hMup : (N:ℝ)*Ma ≤ ((N:ℝ)*M)*x^(margin/200) := by
      calc
        _ ≤ 2*x := hNU
        _ ≤ (N:ℝ)*M*(8*(log x)^P) := by linarith only [hNM,
            show 4*(N:ℝ)*M*(log x)^P = ((N:ℝ)*M*(8*(log x)^P))/2 by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
    exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hMup) hNp
  have hCap : (2:ℝ)^j ≤ 2*dispY x margin*baseModulus Q R S/Ma := by
    have hMa : 0 < (Ma:ℝ) := hMp.trans_le (Nat.cast_le.mpr hMle)
    apply (le_div_iff₀ hMa).mpr
    have h1 := mul_le_mul_of_nonneg_right hj hMa.le
    have h2 := mul_le_mul_of_nonneg_left hMratio
      (show 0 ≤ 2*x^(margin/200)*baseModulus Q R S/M by unfold baseModulus; positivity)
    refine h1.trans (h2.trans_eq ?_)
    unfold dispY
    rw [show margin/100 = margin/200+margin/200 by ring, rpow_add hx₀]
    field_simp <;> ring
  have hSmall : (2:ℝ)^j ≤ x^7 := by
    have hq : q ≤ 1 := by linarith only [hshape.short,ht',hm]
    have hr : r ≤ 1 := by linarith only [hshape.diagonal,hshape.s_nonneg,ht,hm]
    have hs : s ≤ 1 := by linarith only [hshape.diagonal,hshape.r_nonneg,ht,hm]
    have cap {n : ℕ} {v : ℝ} (hn : (n:ℝ) ≤ 2*x^v) (hv : v ≤ 1) :
        (n:ℝ) ≤ 2*x := hn.trans (by
      simpa only [rpow_one] using mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hx₁ hv) (by norm_num : (0:ℝ) ≤ 2))
    have hB : baseModulus Q R S ≤ 32*x^5 := by
      unfold baseModulus
      calc
        _ ≤ (2*x)*(2*x)^2*(2*x)^2 := by gcongr <;> apply cap <;> assumption
        _ = _ := by ring
    have hX' : x^(margin/200) ≤ x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁ (show margin/200 ≤ 1 by linarith)
    calc
      _ ≤ 2*x^(margin/200)*baseModulus Q R S/M := hj
      _ ≤ 2*x*(32*x^5)/1 := by
        have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
        gcongr
        unfold baseModulus
        positivity
      _ = 64*x^6 := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ x^6 by positivity)
        convert h using 1 <;> ring
  have hCnt : (j:ℝ)+1 ≤ L*(1+log x) := by
    have h := log_le_log (show 0 < (2:ℝ)^j by positivity) hSmall
    rw [log_pow,log_pow] at h
    have h' : (j:ℝ) ≤ 7*log x/log 2 := (le_div_iff₀ hlog2).mpr h
    unfold L
    have hd : 0 ≤ 7/log 2 := by positivity
    linarith only [h',hlog,hd,show (1+7/log 2)*(1+log x) =
      1+7/log 2+log x+7*log x/log 2 by ring]
  have hjPay : ((j:ℝ)+1)*x^(-(margin/80)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hCnt (by positivity)).trans hSpend
  let β := splitWeight R S (fun r s => ρ r*σ s)
  have hBand' (k : ℕ) (hk : k ∈ range (j+1)) :
      ‖rawCut α β M N Q R S (freqs (2*(2^k))) (freqCut (2^k))‖ ≤
        C*((N:ℝ)^2/Q)*x^(-(margin/40)) := by
    have hk' : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    apply hBand (Ma := Ma) ht ht' hshape hNlo hNhi (by linarith only [hNL,hx₀]) hNU
      hQ' hR' hS' hLarge hM hMle hN hQ hR hS (Nat.one_le_pow _ _ (by decide)) _ hK hKpow
      hα hρ hσ hoρ hoσ hDiv
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk').trans hCap
  rw [rawCut_cutoff_sum]
  calc
    _ ≤ ∑ k ∈ range (j+1), ‖rawCut α β M N Q R S (freqs (2*(2^k))) (freqCut (2^k))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (j+1), C*((N:ℝ)^2/Q)*x^(-(margin/40)) := sum_le_sum hBand'
    _ = (C*((N:ℝ)^2/Q)*x^(-(margin/80)))*(((j:ℝ)+1)*x^(-(margin/80))) := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,
        show -(margin/40) = -(margin/80)+ -(margin/80) by ring,rpow_add hx₀]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hjPay (by positivity :
      0 ≤ C*((N:ℝ)^2/Q)*x^(-(margin/80)))

end
end Chen1715.Pascadi

end PartPascalCutoff

section PartPascalFinal

open Filter Finset Real ChenSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.Pascadi

noncomputable section

 
theorem eventually_pascadi_goodPairs (P B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {t q r s : ℝ} {M N Q R S j : ℕ} {α ρ σ : ℕ → ℂ},
        28/100 ≤ t → t ≤ 44/100 → ChenTriangle.TripleShape (1/10^8) t q r s →
        x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/(log x)^P ≤ 4*(N:ℝ)*M → (N:ℝ)*M ≤ x →
        (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
        x^((1/2:ℝ)-(1/10^8)/10000) ≤ 8*(Q:ℝ)*R*S →
        3 ≤ M → 3 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
        (2:ℝ)^j ≤ 2*x^((1/10^8:ℝ)/200)*baseModulus Q R S/M →
        (∀ i ∈ Icc N (2*N), ‖α i‖ ≤ (log x)^4*(i.divisors.card:ℝ)^B) →
        (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ (r.divisors.card:ℝ)^B) →
        (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ (s.divisors.card:ℝ)^B) →
        (∀ r, ¬ Odd r → ρ r = 0) → (∀ s, ¬ Odd s → σ s = 0) →
        ‖rawCut α (splitWeight R S (fun r s => ρ r*σ s)) M N Q R S
          (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤ C*((N:ℝ)^2/Q)*x^(-((1/10^8:ℝ)/80)) := by
  let margin : ℝ := 1/10^8
  have hm : 0 < margin := by norm_num [margin]
  have hm₁ : margin ≤ 1 := by norm_num [margin]
  obtain ⟨A,hA,hBound⟩ := eventually_rawCut_power P (margin := margin) rfl.le hm₁ hm.le
  obtain ⟨P₀,hP₀⟩ := exists_nat_ge (2000/margin)
  have hP : 20 ≤ (P₀:ℝ)*margin/100 := by
    have h := (div_le_iff₀ hm).mp hP₀
    linarith
  have hδ : 0 < margin/20000 := by positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [hBound,eventually_powerBudget hm hm₁ hm hP,
    eventually_powerBudget hm hm₁ (half_pos hm) hP,
    eventually_divisor_power_divK (j := B) hm hm, eventually_divisor_power_divK (j := 1) hm hm,
    eventually_divisor_power_divK (j := B) hm (half_pos hm),
    eventually_power_log_le 2 4 0 hδ, eventually_ge_atTop (64:ℝ)]
    with x hBound pb pb' hDiv hDiv₁ hDiv' hLog hx
  intro t q r s M N Q R S j α ρ σ ht ht' hshape hNlo hNhi hNMl hNMu hQ' hR' hS' hLarge
    hM hN hQ hR hS hj hα hρ hσ hoρ hoσ
  have ht1 : t ≤ 1 := by linarith only [ht']
  have hr1 : r ≤ 1 := by linarith only [hshape.diagonal,hshape.s_nonneg,ht,hm]
  have hs1 : s ≤ 1 := by linarith only [hshape.diagonal,hshape.r_nonneg,ht,hm]
  have cap {n : ℕ} {v : ℝ} (hn : (n:ℝ) ≤ 2*x^v) (hv : v ≤ 1) :
      (n:ℝ) ≤ 2*x := hn.trans (by
      simpa only [rpow_one] using mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le pb.x_ge hv) (by norm_num : (0:ℝ) ≤ 2))
  have hNx := cap hNhi ht1
  have hRx := cap hR' hr1
  have hSx := cap hS' hs1
  have hx10 : 32*x^3 ≤ x^10 := by
    calc
      _ ≤ x*x^3 := mul_le_mul_of_nonneg_right ((by norm_num : (32:ℝ) ≤ 64).trans hx) (by positivity)
      _ = x^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ pb.x_ge (by decide)
  have hDx : 4*x ≤ x^10 := by
    refine le_trans ?_ hx10
    have hp : x ≤ x^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ pb.x_ge (by decide : (1:ℕ) ≤ 3)
    exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
  have hx₀ : 0 < x := by linarith
  have hSmall : dispDelta margin (margin/2) = margin/20000 := by
    unfold dispDelta
    rw [min_eq_right (by linarith only [hm])]
    ring
  have hLarge' : dispDelta margin margin = margin/10000 := min_self _
  have hLog' : 2*(log x)^4 ≤ x^(margin/20000) := by
    rw [rpow_ofNat,neg_zero,rpow_zero,rpow_neg hx₀.le,← div_eq_mul_inv] at hLog
    simpa only [one_mul] using (div_le_iff₀ (rpow_pos_of_pos hx₀ _)).mp hLog
  have hLogSpend : (log x)^4*(dispK x margin (margin/2):ℝ) ≤ dispK x margin margin := by
    have hKbig : x^(dispDelta margin margin) ≤ (dispK x margin margin:ℝ) := Nat.le_ceil _
    have hKsmall : (dispK x margin (margin/2):ℝ) ≤ 2*x^(margin/20000) := by
      simpa only [hSmall] using pb'.k_le
    calc
      _ ≤ (log x)^4*(2*x^(margin/20000)) := mul_le_mul_of_nonneg_left hKsmall (by positivity)
      _ ≤ x^(margin/20000)*x^(margin/20000) := by
        have h := mul_le_mul_of_nonneg_right hLog' (rpow_nonneg hx₀.le (margin/20000))
        simpa only [mul_left_comm ((log x)^4) (2:ℝ),mul_assoc] using h
      _ = x^(dispDelta margin margin) := by
        rw [← rpow_add hx₀,hLarge']
        congr 1
        ring
      _ ≤ _ := hKbig
  have hw {W : ℕ} {ζ : ℕ → ℂ} (hW : (W:ℝ) ≤ 2*x)
      (hζ : ∀ n ∈ Icc W (2*W), ‖ζ n‖ ≤ (n.divisors.card:ℝ)^B)
      (n : ℕ) (hn : n ∈ Icc W (2*W)) : ‖ζ n‖ ≤ (dispK x margin margin:ℝ) := by
    have hn2 : (n:ℝ) ≤ 2*W := by exact_mod_cast (mem_Icc.mp hn).2
    have hnX : (n:ℝ) ≤ x^10 := (by linarith only [hn2,hW] : (n:ℝ) ≤ 4*x).trans hDx
    exact (hζ n hn).trans (by exact_mod_cast hDiv n hnX)
  have hK (k : ℕ × ℕ × ℕ) (hk : k ∈ DispLabel.keyWindow N Q R S) :
      k.2.1.divisors.card ≤ dispK x margin margin ∧ k.2.2.divisors.card ≤ dispK x margin margin := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hk).2
    have hb : (k.2.1:ℝ) ≤ 4*(N:ℝ)*R := by
      exact_mod_cast (show k.2.1 ≤ 4*N*R by simpa only [mul_assoc] using (mem_Icc.mp h₁).2)
    have hc : (k.2.2:ℝ) ≤ 8*(N:ℝ)*R*S := by
      exact_mod_cast (show k.2.2 ≤ 8*N*R*S by simpa only [mul_assoc] using (mem_Icc.mp h₂).2)
    have hb' : (k.2.1:ℝ) ≤ x^10 := hb.trans ((show 4*(N:ℝ)*R ≤ 16*x^2 from by
      calc
        _ ≤ 4*(2*x)*(2*x) := by gcongr
        _ = _ := by ring).trans ((show 16*x^2 ≤ 32*x^3 from by
          have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ x by linarith) (sq_nonneg x)
          nlinarith only [hh,sq_nonneg x]).trans hx10))
    have hc' : (k.2.2:ℝ) ≤ x^10 := hc.trans ((show 8*(N:ℝ)*R*S ≤ 64*x^3 from by
      calc
        _ ≤ 8*(2*x)*(2*x)*(2*x) := by gcongr
        _ = _ := by ring).trans (by
        calc
          _ ≤ x*x^3 := mul_le_mul_of_nonneg_right hx (by positivity)
          _ = x^4 := by ring
          _ ≤ x^10 := pow_le_pow_right₀ pb.x_ge (by decide)))
    exact ⟨by simpa using hDiv₁ _ hb',by simpa using hDiv₁ _ hc'⟩
  have hα' (i : ℕ) (hi : i ∈ Icc N (2*N)) : ‖α i‖ ≤ (dispK x margin margin:ℝ) := by
    have hi2 : (i:ℝ) ≤ 2*N := by exact_mod_cast (mem_Icc.mp hi).2
    have hiX : (i:ℝ) ≤ x^10 := (by linarith only [hi2,hNx] : (i:ℝ) ≤ 4*x).trans hDx
    exact (hα i hi).trans ((mul_le_mul_of_nonneg_left
      (by exact_mod_cast hDiv' i hiX : (i.divisors.card:ℝ)^B ≤ dispK x margin (margin/2))
      (by positivity)).trans hLogSpend)
  exact hBound ht ht' hshape hNlo hNhi hNMl hNMu hQ' hR' hS' hLarge hM hN hQ hR hS hj
    pb.k_ge pb.spectrum hα' (hw hRx hρ) (hw hSx hσ) hoρ hoσ hK

end
end Chen1715.Pascadi

end PartPascalFinal
