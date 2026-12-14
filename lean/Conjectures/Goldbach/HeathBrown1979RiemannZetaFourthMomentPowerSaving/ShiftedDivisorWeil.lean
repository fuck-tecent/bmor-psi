import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilTails
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorDyadicBridge

namespace HeathBrown1979

open Real MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

noncomputable section

private abbrev swModuli (M : ℝ) (h g : ℕ) := Finset.Icc 1 (weilDivisorLimit M h g)

private abbrev swRows (M : ℝ) (h g a : ℕ) :=
  (swModuli M h g).filter (fun r => r.Coprime a)

private def swAP (h g a r : ℕ) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) : ℂ :=
  ((g*r : ℕ) : ℂ)⁻¹ * (if k = 0 then 0 else weilAPFourierTerm h g a r M γ W k)

private def swPair (h g a r : ℕ) (M γ : ℝ) (W : ℝ → ℂ) : ℂ :=
  (((weilAPModulus g a r : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑' k : ℤ, if k = 0 then 0 else weilAPFourierTerm h g a r M γ W k

private def swBlock (h g j : ℕ) (M γ : ℝ) (W : ℝ → ℂ) : ℂ :=
  ∑ a ∈ swModuli M h g, (a:ℂ)⁻¹ * ∑' k : ℤ,
    weilFirstPoissonTerm g (h/g) a M (2^j) γ (-1) (weilHyperbolaDyad M h g a j W) k

private lemma swAP_summable {h g a r : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hM : 0 < M) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r)
    (hW : ContDiff ℝ 2 W) (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0) :
    Summable (swAP h g a r M γ W) := by
  have H := weilAPFourierTerm_summable (γ := γ) (h := h) hM hg ha hr hW hs
  apply Summable.mul_left
  apply (summable_congr_cofinite ?_).mp H
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with k hk
  simp [hk]

private lemma swDensity (h g a r : ℕ) (M γ : ℝ) (W : ℝ → ℂ) :
    (a:ℂ)⁻¹ * (∑' k : ℤ, swAP h g a r M γ W k) = swPair h g a r M γ W := by
  simp only [swAP,tsum_mul_left,swPair,weilAPModulus,Nat.cast_mul,mul_inv_rev,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

private lemma swAP_large {h g a r : ℕ} {M : ℝ} (hM : 0 < M) (hg : 0 < g)
    (hr : weilDivisorLimit M h g < r) (γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    swAP h g a r M γ W k = 0 := by
  have hgr : 2*Real.sqrt (4*M+h) < (g:ℝ)*r := by
    have he := (Nat.floor_lt (by positivity : 0 ≤ 2*Real.sqrt (4*M+h)/g)).mp hr
    simpa [mul_comm] using (div_lt_iff₀ (Nat.cast_pos.mpr hg : (0:ℝ)<g)).mp he
  have hz (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) : weilDivisorWeight h g a r x = 0 := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ 2*Real.sqrt (4*M+h)) hgr
    have hratio : (2:ℝ) ≤ ((g:ℝ)*r)^2/x := (le_div_iff₀ hx0).mpr (by
      nlinarith only [hsq,Real.sq_sqrt (by positivity : 0 ≤ 4*M+h),hx.2,Nat.cast_nonneg (α:=ℝ) h])
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hratio
    simp [weilDivisorWeight,w0_eq_zero_of_ge (show 1/2 ≤ Real.log (((g:ℝ)*r)^2/x) by
      linarith only [hl,Real.log_two_gt_d9])]
  have hi : (∫ x in M/2..4*M, weilAPKernel W γ h g a r x *
      eC (-((k:ℝ)*x/weilAPModulus g a r))) = ∫ _x in M/2..4*M, (0:ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp [weilAPKernel,hz x hx]
  simp [swAP,weilAPFourierTerm,hi]

private lemma swPhase (g a r : ℕ) (γ x : ℝ) (k : ℤ) :
    Complex.exp (((γ/x + (-1)*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ):ℝ):ℂ)*Complex.I) =
      Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) * eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
  rw [eC,← Complex.exp_add]
  congr 1
  unfold weilAPModulus
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- In the left orientation the longitudinal Fourier phase has sign `-1`, even
when the transverse divisor exceeds the modulus. -/
private lemma swSample {h g a r : ℕ} {M : ℝ} (hg : g ∣ h) (hc : r.Coprime a)
    (hM : 0 < M) (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r)
    (j : ℕ) (γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    eC (-((k:ℝ)*((h/g:ℕ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/a)) *
      (∫ x in M/2..4*M, (1/((g*r:ℕ):ℂ))*weilHyperbolaDyad M h g a j W x r *
        Complex.exp (((γ/x+(-1)*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ):ℝ):ℂ)*Complex.I)) =
      ((weilTransverseDyad j r:ℂ)*((g*r:ℕ):ℂ)⁻¹) * weilAPFourierTerm h g a r M γ W k := by
  rw [weilAPFourierTerm_left_invVal hg hc hg0 ha hr]
  have hchar : -((k:ℝ)*((h/g:ℕ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/a) =
      -(k:ℝ)*((h/g:ℕ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/a := by ring
  have hi : (∫ x in M/2..4*M, (1/((g*r:ℕ):ℂ))*weilHyperbolaDyad M h g a j W x r *
      Complex.exp (((γ/x+(-1)*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ):ℝ):ℂ)*Complex.I)) =
      ((weilTransverseDyad j r:ℂ)*((g*r:ℕ):ℂ)⁻¹) * ∫ x in M/2..4*M,
        weilAPKernel W γ h g a r x * eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [weilHyperbolaDyad_nat hM hg0 ha hr hx,swPhase]
    unfold weilAPKernel
    rw [one_div]
    ring
  rw [hi,hchar,mul_left_comm]

private lemma swTerm {h g a : ℕ} {M : ℝ} (hg : g ∣ h) (hg0 : 0 < g) (ha : 0 < a)
    (hM : 0 < M) (j : ℕ) (γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    weilFirstPoissonTerm g (h/g) a M (2^j) γ (-1) (weilHyperbolaDyad M h g a j W) k =
      ∑ r ∈ swRows M h g a, (weilTransverseDyad j r:ℂ) * swAP h g a r M γ W k := by
  by_cases hk : k = 0
  · simp [weilFirstPoissonTerm,swAP,hk]
  let R := (2:ℝ)^j
  let T := (Finset.Icc ⌈R/2⌉₊ ⌊4*R⌋₊).filter (fun r => r.Coprime a)
  have hR : 0 < R := by dsimp [R]; positivity
  have hrpos {r : ℕ} (hr : r ∈ T) : 0 < r := by
    have he := Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    exact Nat.cast_pos.mp (by linarith : 0 < (r:ℝ))
  calc _ = ∑ r ∈ T, (weilTransverseDyad j r:ℂ) * swAP h g a r M γ W k := by
          simp only [weilFirstPoissonTerm,hk,ite_false]
          refine Finset.sum_congr rfl fun r hr => ?_
          simpa only [swAP,hk,ite_false,mul_assoc] using
            swSample hg (Finset.mem_filter.mp hr).2 hM hg0 ha (hrpos hr) j γ W k
    _ = _ := by
          apply Finset.sum_congr_of_eq_on_inter
          · intro r hr hn
            have hc := (Finset.mem_filter.mp hr).2
            have he : weilDivisorLimit M h g < r := by
              by_contra! hle
              exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpos hr,hle⟩,hc⟩)
            rw [swAP_large hM hg0 he,mul_zero]
          · intro r hr hn
            have hz : (r:ℝ) ∉ Icc (R/2) (4*R) := fun hx => hn (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hx.1,(Nat.le_floor_iff (by positivity)).mpr hx.2⟩,
                (Finset.mem_filter.mp hr).2⟩)
            simp [weilTransverseDyad_support j r hz]
          · intros; rfl

private lemma swBlock_expand {h g : ℕ} {M γ : ℝ} {W : ℝ → ℂ} (hg : g ∣ h) (hg0 : 0 < g)
    (hM : 0 < M) (hW : ContDiff ℝ 2 W) (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0) (j : ℕ) :
    swBlock h g j M γ W = ∑ a ∈ swModuli M h g, ∑ r ∈ swRows M h g a,
      (weilTransverseDyad j r:ℂ) * swPair h g a r M γ W := by
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 := (Finset.mem_Icc.mp ha).1
  simp_rw [swTerm hg hg0 ha0 hM]
  rw [Summable.tsum_finsetSum (s:=swRows M h g a)
    (f:=fun (r : ℕ) (k : ℤ) => (weilTransverseDyad j r:ℂ) * swAP h g a r M γ W k)
    (fun r hr => (swAP_summable hM hg0 ha0
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1 hW hs).mul_left (weilTransverseDyad j r:ℂ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tsum_mul_left,mul_left_comm,swDensity]

private lemma swPartition {h g : ℕ} {M γ : ℝ} {W : ℝ → ℂ} (hg : g ∣ h) (hg0 : 0 < g)
    (hM : 0 < M) (hW : ContDiff ℝ 2 W) (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0)
    (J : ℕ) (hmax : (weilDivisorLimit M h g : ℝ) ≤ (2:ℝ)^(J+1)) :
    (∑ a ∈ swModuli M h g, ∑ r ∈ swRows M h g a, swPair h g a r M γ W) =
      ∑ j ∈ Finset.range (J+1), swBlock h g j M γ W := by
  symm
  simp_rw [swBlock_expand hg hg0 hM hW hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  have hd := weilTransverseDyad_sum (r:=(r:ℝ)) (by exact_mod_cast hr1) J
    ((show (r:ℝ) ≤ weilDivisorLimit M h g by exact_mod_cast hr2).trans hmax)
  rw [← Finset.sum_mul,← Complex.ofReal_sum,hd,Complex.ofReal_one,one_mul]

private lemma swLimit {M : ℝ} {h g : ℕ} (hM : 64 ≤ M) (hhM : (h:ℝ) ≤ M^(1/3:ℝ))
    (hg : 0 < g) (hgh : g ≤ h) :
    1 ≤ weilDivisorLimit M h g ∧
      (g:ℝ)*(weilDivisorLimit M h g:ℝ) ≤ 8*Real.sqrt M ∧ (weilDivisorLimit M h g:ℝ) ≤ M := by
  have hM0 : 0 ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hhS : (h:ℝ) ≤ Real.sqrt M := hhM.trans (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  have hh' := hhS.trans (Real.sqrt_le_self_iff.mpr (Or.inr hM1))
  have hgp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgs := (show (g:ℝ) ≤ h by exact_mod_cast hgh).trans hhS
  have hY : Real.sqrt (4*M+h) ≤ 4*Real.sqrt M :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hh',Real.sq_sqrt hM0,hM0])
  have h8 : 8 ≤ Real.sqrt M := by
    calc (8:ℝ) = Real.sqrt 64 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hM
  have hsm : 8*Real.sqrt M ≤ M := by
    nlinarith only [Real.sq_sqrt hM0,mul_nonneg (Real.sqrt_nonneg M) (sub_nonneg.mpr h8)]
  have hu : (weilDivisorLimit M h g : ℝ) ≤ 2*Real.sqrt (4*M+h)/g := Nat.floor_le (by positivity)
  have hgL : (g:ℝ)*(weilDivisorLimit M h g:ℝ) ≤ 8*Real.sqrt M := by
    linarith only [(le_div_iff₀ hgp).mp hu,hY]
  refine ⟨(Nat.le_floor_iff (by positivity)).mpr ?_, hgL, ?_⟩
  · rw [Nat.cast_one,le_div_iff₀ hgp,one_mul]
    have hle := Real.sqrt_le_sqrt (show M ≤ 4*M+h by linarith [Nat.cast_nonneg (α:=ℝ) h])
    linarith only [hgs,hle,Real.sqrt_nonneg (4*M+h)]
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hg1).trans (hgL.trans hsm)

private lemma swDyadCount {M e : ℝ} {J : ℕ} (hM : 1 ≤ M) (he : 0 < e)
    (hJ : (2:ℝ)^J ≤ M) : ((J+1:ℕ):ℝ) ≤ (1+2/e)*M^e := by
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^J) hJ
  rw [Real.log_pow] at hl
  have hhalf := mul_le_mul_of_nonneg_left
    (show (1/2:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) J)
  push_cast
  calc (J:ℝ)+1 ≤ 2*(M^e/e)+M^e := by
         linarith only [hl,hhalf,Real.log_le_rpow_div (zero_le_one.trans hM) he,
           Real.one_le_rpow hM he.le]
    _ = _ := by ring

/-- Sum the transverse blocks over each full interval of moduli before taking norms.
The number of transverse scales and the number of divisors of the shift each cost
at most one third of the exponent allowance. -/
theorem doublePoissonNonzero_bound : HasDoublePoissonNonzeroBound := by
  intro δ hδ
  let e := δ/3
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨C,hC,H⟩ := weilFirstPoissonModuli_bound he
  obtain ⟨K,hK,HK⟩ := weilHyperbolaDyad_test
  obtain ⟨D,hD,HD⟩ := divisor_card_le_rpow he
  let Q := 1+2/e
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨4*D*Q*C*K,by positivity,?_⟩
  intro h M γ A W hh hM hhM hγ _ hA hW hs hj
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hhm : (h:ℝ) ≤ M := hhM.trans ((Real.rpow_le_rpow_of_exponent_le hM1
    (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  let E := C*(K*A*M)*M^(-(1/4:ℝ)+e)*(1+γ/M)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let row (g : ℕ) := ∑ a ∈ swModuli M h g, ∑ r ∈ swRows M h g a, swPair h g a r M γ W
  have hr (g : ℕ) (hg : g ∈ h.divisors) : ‖row g‖ ≤ (Q*M^e)*E := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hgd := Nat.dvd_of_mem_divisors hg
    have hgp : (0:ℝ) < g := Nat.cast_pos.mpr hg0
    let L := weilDivisorLimit M h g
    let J := Nat.log 2 L
    obtain ⟨hL,hgL,hLM⟩ := swLimit hM hhM hg0 (Nat.le_of_dvd hh hgd)
    have hJL : (2:ℝ)^J ≤ (L:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hL)
    have hLJ : (L:ℝ) ≤ (2:ℝ)^(J+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    have hLU : (L:ℝ) ≤ 8*Real.sqrt M/g := (le_div_iff₀ hgp).mpr (by simpa [mul_comm] using hgL)
    have hd := Nat.div_pos (Nat.le_of_dvd hh hgd) hg0
    have hdM : ((h/g:ℕ):ℝ) ≤ M := (show ((h/g:ℕ):ℝ) ≤ h by exact_mod_cast Nat.div_le_self h g).trans hhm
    have hb (j : ℕ) (hmem : j ∈ Finset.range (J+1)) : ‖swBlock h g j M γ W‖ ≤ E := by
      have hR : (2:ℝ)^j ≤ (L:ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (show j ≤ J by have := Finset.mem_range.mp hmem; omega)).trans hJL
      have ham (a : ℕ) (ha : a ∈ swModuli M h g) : (a:ℝ) ≤ (L:ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp ha).2
      have hF (a : ℕ) (ha : a ∈ swModuli M h g) :
          WeilBoxAmplitude M (2^j) (K*A) (weilHyperbolaDyad M h g a j W) :=
        WeilBoxAmplitude.ofContDiff hM0 (by positivity) (HK hM0 hhm hA
          ((mul_le_mul_of_nonneg_left hR hgp.le).trans hgL)
          ((mul_le_mul_of_nonneg_left (ham a ha) hgp.le).trans hgL) hW hs hj)
      have bound := H (S:=swModuli M h g) (d:=h/g) (g:=g) (A:=(L:ℝ)) (sgn:=-1)
        hM hg0 hd hdM (by exact_mod_cast hL) (one_le_pow₀ (by norm_num)) hLU
        (hR.trans hLU) hγ (mul_nonneg hK.le hA) (by norm_num) (fun a ha =>
          ⟨(Finset.mem_Icc.mp ha).1,by linarith only [ham a ha,Nat.cast_nonneg (α:=ℝ) L]⟩) hF
      have hneg : (g:ℝ)^(-(1/2:ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg0) (by norm_num)
      exact bound.trans (mul_le_of_le_one_right hE hneg)
    dsimp only [row]
    rw [swPartition hgd hg0 hM0 (hW.of_le (by norm_num)) hs J hLJ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (swDyadCount hM1 he (hJL.trans hLM)) hE
  have hcard := (HD h hh).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg h) hhm he.le) hD.le)
  have epow : M^e*M^e*M^(-(1/4:ℝ)+e) = M^(-(1/4:ℝ)+δ) := by
    rw [← Real.rpow_add hM0,← Real.rpow_add hM0]
    congr 1; dsimp [e]; ring
  change ‖(4:ℂ)*∑ g ∈ h.divisors, row g‖ ≤ _
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  calc 4*‖∑ g ∈ h.divisors, row g‖ ≤ 4*∑ g ∈ h.divisors, (Q*M^e)*E :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hr)) (by norm_num)
    _ = 4*((h.divisors.card:ℝ)*((Q*M^e)*E)) := by simp [nsmul_eq_mul]
    _ ≤ 4*((D*M^e)*((Q*M^e)*E)) := by gcongr
    _ = _ := by rw [← epow]; dsimp only [E]; ring

theorem shifted_divisor_osc_asymp : HasPerShiftOscWeil :=
  perShiftOscWeil_of_nonzero doublePoissonNonzero_bound

end
end HeathBrown1979
