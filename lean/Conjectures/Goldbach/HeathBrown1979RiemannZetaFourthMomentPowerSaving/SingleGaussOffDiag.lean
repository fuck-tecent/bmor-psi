import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.V4ToV0Stirling
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorOsc
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.WindowTimeIBP
import Mathlib.Analysis.Complex.HasPrimitives

namespace HeathBrown1979

open Real MeasureTheory Set Filter

noncomputable section

private def sgX (p : ℕ × ℕ) : ℝ := ((p.1 * (p.1 + p.2) : ℕ) : ℝ)

private def sgWeight (p : ℕ × ℕ) : ℝ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) / sgX p ^ (3/2 : ℝ)

private lemma sgWeight_nonneg (p : ℕ × ℕ) : 0 ≤ sgWeight p := by
  dsimp [sgWeight, sgX]; split_ifs <;> positivity

private lemma sgWeight_summable : Summable sgWeight := by
  obtain ⟨C, hC, hτ⟩ := divisor_card_le_rpow (ε := 1/4) (by norm_num)
  let g (n : ℕ) : ℝ := ((n : ℝ) ^ (5/4 : ℝ))⁻¹
  have hg : Summable g := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hg0 (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hp := hg.mul_of_nonneg hg hg0 hg0
  have hi : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  refine ((hp.comp_injective hi).mul_left (C ^ 2)).of_nonneg_of_le sgWeight_nonneg ?_
  rintro ⟨m,h⟩
  by_cases hz : m = 0 ∨ h = 0
  · simp only [sgWeight, hz, ↓reduceIte]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (hg0 _) (hg0 _))
  push Not at hz
  have hm := Nat.pos_of_ne_zero hz.1
  have hn : 0 < m + h := by omega
  have hx : 0 < ((m : ℝ) * ((m + h : ℕ) : ℝ)) :=
    mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)
  simp only [sgWeight, sgX, hz.1, hz.2, or_self, ↓reduceIte, Nat.cast_mul, Function.comp_apply, g]
  calc _ ≤ (C * (m : ℝ) ^ (1/4 : ℝ) * (C * ((m+h : ℕ) : ℝ) ^ (1/4 : ℝ))) /
        ((m : ℝ) * ((m+h : ℕ) : ℝ)) ^ (3/2 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul (hτ m hm) (hτ (m+h) hn) (by positivity) (by positivity))
          (by positivity)
    _ = C ^ 2 * ((((m : ℝ) * ((m+h : ℕ) : ℝ)) ^ (1/4 : ℝ)) /
        (((m : ℝ) * ((m+h : ℕ) : ℝ)) ^ (3/2 : ℝ))) := by
          simp only [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (m+h))]; ring
    _ = _ := by
      rw [← Real.rpow_sub hx, show (1/4 : ℝ)-3/2 = -(5/4) by norm_num,
        Real.rpow_neg hx.le, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (m+h))]
      simp [mul_comm]

/-- The two axes are excluded in both Dirichlet series. -/
def singleGaussTerm (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else offDiagTerm t p.1 p.2

private lemma sgNormTerm {p : ℕ × ℕ} (hz : ¬ (p.1 = 0 ∨ p.2 = 0)) (t : ℝ) :
    ‖singleGaussTerm p t‖ =
      (((p.1.divisors.card * (p.1+p.2).divisors.card : ℕ) : ℝ) / Real.sqrt (sgX p)) *
        ‖V4 1 t (sgX p)‖ := by
  have hm : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < ((p.1+p.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [singleGaussTerm, hz, ↓reduceIte, offDiagTerm, sgX, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn hm), Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, Real.rpow_zero, mul_one]

private lemma sgExtract {t R : ℝ} {p : ℕ × ℕ} (_hR : 0 ≤ R)
    (hV : 0 < sgX p → ‖V4 1 t (sgX p)‖ ≤ R / sgX p) :
    ‖singleGaussTerm p t‖ ≤ R * sgWeight p := by
  by_cases hz : p.1 = 0 ∨ p.2 = 0
  · simp [singleGaussTerm, sgWeight, hz]
  have hx : 0 < sgX p := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [sgNormTerm hz, sgWeight, ite_eq_right hz]
  refine (mul_le_mul_of_nonneg_left (hV hx) (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
  ring

private lemma sgMajorant {a b : ℝ} (ha : 2 ≤ a) (_hab : a ≤ b) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p t, t ∈ Icc a b → ‖singleGaussTerm p t‖ ≤ R * sgWeight p := by
  obtain ⟨C, hC, hV⟩ := norm_V4_le (c := 1) (by norm_num) one_ne_zero
  refine ⟨C * b ^ 2, by positivity, ?_⟩
  intro p t ht
  apply sgExtract (by positivity)
  intro hx
  have hb := hV (ha.trans ht.1) hx
  rw [Real.rpow_one] at hb
  refine hb.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [ha, ht.1]) ht.2 2) hC.le) hx.le

theorem singleGauss_uniform_series {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) => fun t => ∑ p ∈ s, singleGaussTerm p t)
      (fun t => ∑' p, singleGaussTerm p t) atTop (Icc a b) := by
  obtain ⟨R, _, hR⟩ := sgMajorant ha hab
  exact tendstoUniformlyOn_tsum (sgWeight_summable.mul_left R) hR

private lemma sgContinuous {s : Set ℝ} (p : ℕ × ℕ)
    (hV : ∀ x : ℝ, 0 < x → ContinuousOn (fun t => V4 1 t x) s) :
    ContinuousOn (singleGaussTerm p) s := by
  change ContinuousOn (fun t => if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm t p.1 p.2) _
  by_cases hz : p.1 = 0 ∨ p.2 = 0
  · simp only [hz, ↓reduceIte]; exact continuousOn_const
  have hm : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < ((p.1+p.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < sgX p := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  simp only [hz, ↓reduceIte, offDiagTerm]
  refine (continuousOn_const.mul ?_).mul (hV _ hx)
  exact (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const)
    (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hn hm).ne'))).continuousOn

private lemma sgTsumSwap {H : ℕ × ℕ → ℂ} (hs : Summable H) :
    (∑' p, H p) = ∑' h : ℕ, ∑' m : ℕ, H (m,h) := by
  have h := hs.comp_injective Prod.swap_injective
  calc _ = ∑' p : ℕ × ℕ, H p.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq H).symm
    _ = _ := h.tsum_prod

private theorem sgIntegralSwap {a b R : ℝ} (hab : a ≤ b)
    (hcont : ∀ p, ContinuousOn (singleGaussTerm p) (Icc a b))
    (hbd : ∀ p t, t ∈ Icc a b → ‖singleGaussTerm p t‖ ≤ R * sgWeight p)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Icc a b)) :
    (∫ t in a..b, W t * offDiagSum t) = 4 * (∑' h : ℕ, if h = 0 then (0 : ℂ)
      else ∑' m : ℕ, if m = 0 then (0 : ℂ) else
        ∫ t in a..b, (W t : ℂ) * offDiagTerm t m h).re := by
  classical
  let F (p : ℕ × ℕ) (t : ℝ) := (W t : ℂ) * singleGaussTerm p t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  have hc (p) : ContinuousOn (F p) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact (Complex.continuous_ofReal.comp_continuousOn hW).mul
      (hcont p)
  have hu : TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) => fun t => ∑ p ∈ s, F p t)
      (fun t => ∑' p, F p t) atTop (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply tendstoUniformlyOn_tsum (sgWeight_summable.mul_left ((max M 0) * R))
    intro p t ht
    dsimp [F]; rw [norm_mul, Complex.norm_real, mul_assoc]
    exact mul_le_mul ((hM t ht).trans (le_max_left ..)) (hbd p t ht) (norm_nonneg _) (le_max_right ..)
  have hfc : ∀ᶠ (s : Finset (ℕ × ℕ)) in atTop, ContinuousOn (fun t => ∑ p ∈ s, F p t) (uIcc a b) :=
    Eventually.of_forall fun s => continuousOn_finsetSum s fun p _ => hc p
  have hsum : HasSum (fun p => ∫ t in a..b, F p t) (∫ t in a..b, ∑' p, F p t) := by
    have hlim := hu.tendsto_intervalIntegral_of_continuousOn (μ := volume) hfc
    change Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, ∫ t in a..b, F p t) atTop _
    simpa only [intervalIntegral.integral_finsetSum (fun p _ => (hc p).intervalIntegrable)] using hlim
  have hpt (t) (ht : t ∈ uIcc a b) :
      W t * offDiagSum t = 4 * (∑' p, F p t).re := by
    rw [uIcc_of_le hab] at ht
    have hs : Summable (fun p => singleGaussTerm p t) := Summable.of_norm_bounded
      (sgWeight_summable.mul_left R) (fun p => hbd p t ht)
    dsimp only [F]; rw [tsum_mul_left, sgTsumSwap hs]
    have he (h : ℕ) : (∑' m, singleGaussTerm (m,h) t) = if h = 0 then (0 : ℂ) else
        ∑' m : ℕ, if m = 0 then 0 else offDiagTerm t m h := by
      by_cases hh : h=0 <;> simp [singleGaussTerm,hh]
    simp only [he, offDiagSum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  congr 1
  rw [show (∫ t in a..b, (∑' p, F p t).re) = (∫ t in a..b, ∑' p, F p t).re from
    Complex.reCLM.intervalIntegral_comp_comm (hu.continuousOn hfc.frequently).intervalIntegrable]
  congr 1
  let H (p : ℕ × ℕ) := ∫ t in a..b, F p t
  have hs : Summable (fun p : ℕ × ℕ => H p.swap) := hsum.summable.comp_injective Prod.swap_injective
  calc _ = ∑' p, H p := hsum.tsum_eq.symm
    _ = ∑' p : ℕ × ℕ, H p.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq H).symm
    _ = _ := by
      rw [hs.tsum_prod]; refine tsum_congr fun h => ?_
      by_cases hh : h = 0
      · simp [hh, H, F, singleGaussTerm]
      · rw [ite_eq_right hh]; refine tsum_congr fun m => ?_
        by_cases hm : m = 0 <;> simp [H, F, singleGaussTerm, hh, hm]

/-- Exact Fubini identity for the normalized Gaussian window, unfolded on the left
so that the module defining `gaussWin` can depend on it without a cycle. -/
theorem singleGauss_window_swap {A B a b G : ℝ} (hAB : A ≤ B) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, ((1 / (Real.sqrt Real.pi * G)) *
        ∫ u in A..B, Real.exp (-((t-u)/G)^2)) * f t) =
      (1 / (Real.sqrt Real.pi * G)) *
        ∫ u in A..B, ∫ t in a..b, Real.exp (-((t-u)/G)^2) * f t := by
  let K (u t : ℝ) := Real.exp (-((t-u)/G)^2) * f t
  have hcont : ContinuousOn (Function.uncurry (fun u t => (K u t : ℂ))) (Icc A B ×ˢ Icc a b) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.2-p.1)/G)^2))).continuousOn.mul
      (hf.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have heq := intervalIntegral_swap_of_continuousOn hAB hab hcont
  simp only [intervalIntegral.integral_ofReal, Complex.ofReal_inj] at heq
  rw [← heq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [K]; rw [intervalIntegral.integral_mul_const]; ring

private lemma sgTailPower {T t x δ k : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) (ht' : t ≤ 3*T)
    (hx : T ^ (2 + δ) < x) (hk : 0 ≤ k) (hδk : δ*k = 7) :
    (t^2/x) ^ (1+k) ≤ 9 ^ (1+k) * T ^ (-5 : ℝ) / x := by
  have hT0 : 0 < T := by linarith only [hT]
  have hx0 : 0 < x := (Real.rpow_pos_of_pos hT0 _).trans hx
  have hratio : T^2/x ≤ T ^ (-δ) := by
    rw [Real.rpow_neg hT0.le, ← one_div, div_le_div_iff₀ hx0 (Real.rpow_pos_of_pos hT0 _)]
    rw [one_mul, ← Real.rpow_two, ← Real.rpow_add hT0]; exact hx.le
  have hrk := Real.rpow_le_rpow (by positivity : 0 ≤ T^2/x) hratio hk
  have hs : t^2/x ≤ 9 * (T^2/x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ ht ht' 2).trans_eq (by ring)) hx0.le
  calc _ ≤ (9 * (T^2/x)) ^ (1+k) :=
        Real.rpow_le_rpow (by positivity) hs (by linarith only [hk])
    _ = 9 ^ (1+k) * (T^2/x * (T^2/x) ^ k) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_add (x := T^2/x) (by positivity), Real.rpow_one]
    _ ≤ 9 ^ (1+k) * (T^2/x * (T ^ (-δ)) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk (by positivity)) (by positivity)
    _ = _ := by
        rw [← Real.rpow_mul hT0.le, neg_mul, hδk]
        have he : T^2 * T ^ (-7 : ℝ) = T ^ (-5 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hT0]; norm_num
        rw [← he]; ring

private lemma sgKernelTail (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t x : ℝ}, 1 ≤ T → 2 ≤ t → t ≤ 3*T →
      T ^ (2 + ε/4) < x →
        max ‖V4 1 t x‖ ‖V0 1 t x‖ ≤ C * T ^ (-5 : ℝ) / x := by
  let k := 28 / ε
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 < 1+k := by linarith only [hk]
  obtain ⟨A,hA,h4⟩ := norm_V4_le (c := 1+k) (by linarith only [hc]) hc.ne'
  obtain ⟨B,hB,h0⟩ := norm_V0_le hc
  refine ⟨(max A B) * 9 ^ (1+k), mul_pos (lt_max_of_lt_left hA) (by positivity), ?_⟩
  intro T t x hT ht ht' hx
  have hx0 : 0 < x := (Real.rpow_pos_of_pos (by linarith only [hT]) _).trans hx
  have hp := sgTailPower hT (by linarith only [ht]) ht' hx hk.le
    (show ε / 4 * k = 7 by dsimp [k]; field_simp; ring)
  rw [V4_eq_of_pos zero_lt_one hc ht hx0, V0_eq_of_pos zero_lt_one hc (by linarith only [ht]) hx0]
  apply max_le
  · exact (h4 ht hx0).trans ((mul_le_mul (le_max_left ..) hp (by positivity)
      (hA.le.trans (le_max_left ..))).trans_eq (by ring))
  · exact (h0 (by linarith only [ht]) hx0).trans ((mul_le_mul (le_max_right ..) hp (by positivity)
      (hB.le.trans (le_max_right ..))).trans_eq (by ring))

/-- Uniform absolute large-product tail, with one extra power saved to pay for
the length of the time interval. -/
theorem singleGauss_product_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ}, 1 ≤ T → 2 ≤ t → t ≤ 3*T →
      (∑' p : ℕ × ℕ, if T ^ (2+ε/4) < ((p.1 * (p.1+p.2) : ℕ) : ℝ)
        then ‖singleGaussTerm p t‖ else 0) ≤ C * T ^ (-5 : ℝ) := by
  obtain ⟨K,hK,hbd⟩ := sgKernelTail ε hε
  let S := ∑' p, sgWeight p
  have hS : 0 ≤ S := tsum_nonneg sgWeight_nonneg
  refine ⟨K * (S+1), by positivity, ?_⟩
  intro T t hT ht ht'
  have hT0 : 0 < T := by linarith only [hT]
  let R := K * T ^ (-5 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f (p : ℕ × ℕ) := if T ^ (2+ε/4) < sgX p then ‖singleGaussTerm p t‖ else 0
  have hf0 (p) : 0 ≤ f p := by dsimp [f]; split_ifs <;> positivity
  have hle (p) : f p ≤ R * sgWeight p := by
    dsimp [f]; split_ifs with h
    · exact sgExtract hR fun _ => (le_max_left ..).trans (hbd hT ht ht' h)
    · exact mul_nonneg hR (sgWeight_nonneg _)
  have hs := sgWeight_summable.mul_left R
  have hsum := (hs.of_nonneg_of_le hf0 hle).tsum_le_tsum hle hs
  change (∑' p, f p) ≤ _
  refine hsum.trans ?_
  rw [tsum_mul_left]
  change R*S ≤ _
  calc _ ≤ R*(S+1) := mul_le_mul_of_nonneg_left (by linarith) hR
    _ = _ := by dsimp [R]; ring

/-- Every surviving pair belongs to the advertised range for the smaller divisor. -/
theorem singleGauss_surviving_range {T G ε : ℝ} {m h : ℕ}
    (hT : 0 < T) (hG : 0 < G) (hh : 1 ≤ h)
    (hbox : ((m * (m + h) : ℕ) : ℝ) ≤ T ^ (2 + ε / 4))
    (hfreq : (h : ℝ) ≤ (m : ℝ) / G * T ^ (ε / 8)) :
    G * T ^ (-ε / 8) ≤ (m : ℝ) ∧ (m : ℝ) ≤ T ^ (1 + ε / 8) := by
  have hP := Real.rpow_pos_of_pos hT (ε / 8)
  have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  constructor
  · rw [show -ε / 8 = -(ε / 8) by ring, Real.rpow_neg hT.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ hP).2
    have h' : (1 : ℝ) ≤ (m : ℝ) * T ^ (ε / 8) / G := by
      exact (h1.trans hfreq).trans_eq (by ring)
    simpa using (le_div_iff₀ hG).mp h'
  · have hs : (T ^ (1 + ε / 8)) ^ (2 : ℕ) = T ^ (2 + ε / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      congr 1; push_cast; ring
    push_cast at hbox
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hp : 0 ≤ T ^ (1 + ε / 8) := Real.rpow_nonneg hT.le _
    nlinarith only [hbox, hs, hp, hm, mul_nonneg hm (Nat.cast_nonneg h)]

/-- Square-root saving, uniformly in the center, leaving enough room to
average over a center interval of length `T` with the factor `1/G`. -/
theorem singleGauss_integral_replacement :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 32 ≤ T →
      |∫ t in (T / 8)..(3 * T), Real.exp (-((t-u) / T ^ (7/8 : ℝ)) ^ 2) *
        (offDiagSum t - offDiagSum0 t)| ≤ C * T ^ (1/2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := abs_offDiagSum_sub_offDiagSum0_le (ε := 1/2) (by norm_num)
  refine ⟨3 * C / (8 : ℝ) ^ (-1/2 : ℝ), by positivity, ?_⟩
  intro T u hT
  have hT0 : 0 < T := by linarith only [hT]
  have hab : T / 8 ≤ 3 * T := by linarith only [hT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := T / 8) (b := 3 * T) (C := C * (T / 8) ^ (-1/2 : ℝ))
    (f := fun t => Real.exp (-((t-u) / T ^ (7/8 : ℝ)) ^ 2) * (offDiagSum t - offDiagSum0 t)) (by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      have ht4 : 4 ≤ t := by linarith only [ht.1, hT]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hker := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ((t-u) / T ^ (7/8 : ℝ))))
      refine (mul_le_mul_of_nonneg_right hker (abs_nonneg _)).trans ?_
      rw [one_mul]
      refine (hbd t ht4).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      norm_num
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1.le (by norm_num))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  refine h.trans ?_
  calc C * (T / 8) ^ (-1 / 2 : ℝ) * (3 * T - T / 8)
      ≤ C * (T / 8) ^ (-1 / 2 : ℝ) * (3 * T) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hT0.le (by norm_num)]
      have hpow : T ^ (-1/2 : ℝ) * T = T ^ (1/2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hT0]; congr 1; norm_num
      rw [← hpow]; ring

private def sgDensity (z : ℂ) : ℂ :=
  ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-z ^ 2 / 4)

private def sgCDF (z : ℂ) : ℂ :=
  (gCDF 0 : ℂ) + Complex.wedgeIntegral 0 z sgDensity

private lemma sgCDF_diff : Differentiable ℂ sgCDF := by
  have hd : Differentiable ℂ sgDensity := by unfold sgDensity; fun_prop
  intro z
  have hb : z ∈ Metric.ball (0 : ℂ) (‖z‖+1) := by simp
  exact (differentiableAt_const _).add
    ((hd.differentiableOn.isConservativeOn).hasDerivAt_wedgeIntegral hd.continuous.continuousOn hb).differentiableAt

private lemma sgCDF_real (x : ℝ) : sgCDF x = (gCDF x : ℂ) := by
  have hD (t : ℝ) : sgDensity t = ((1/(2*Real.sqrt Real.pi) * Real.exp (-t^2/4) : ℝ) : ℂ) := by
    simp [sgDensity, Complex.ofReal_exp]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ => hasDerivAt_gCDF t) ((by fun_prop : Continuous
      (fun t : ℝ => 1 / (2 * Real.sqrt Real.pi) * Real.exp (-t^2/4))).intervalIntegrable _ _)
  simp only [sgCDF, Complex.wedgeIntegral, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero,
    zero_mul, add_zero, Complex.ofReal_im, Complex.ofReal_re, intervalIntegral.integral_same,
    smul_zero, hD, intervalIntegral.integral_ofReal, h, Complex.ofReal_sub]
  ring

private lemma sgCDF_strip {z : ℂ} {B : ℝ} (hz : |z.im| ≤ B) :
    ‖sgCDF z‖ ≤ 1 + ((1 / (2*Real.sqrt Real.pi)) * Real.exp (B^2/4)) * B := by
  have hB := (abs_nonneg z.im).trans hz
  have he : sgCDF z = sgCDF z.re + Complex.I *
      ∫ y in 0..z.im, sgDensity ((z.re : ℂ) + y * Complex.I) := by
    simp [sgCDF, Complex.wedgeIntegral, add_assoc]
  rw [he, sgCDF_real]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gCDF_bounds _).1]
    exact (gCDF_bounds _).2
  · rw [norm_mul, Complex.norm_I, one_mul]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := z.im) (f := fun y : ℝ => sgDensity ((z.re : ℂ) + y * Complex.I))
      (C := 1/(2*Real.sqrt Real.pi) * Real.exp (B^2/4)) (by
        intro y hy
        have hy' : |y| ≤ B := by
          rcases le_total 0 z.im with hi | hi
          · rw [uIoc_of_le hi] at hy
            rw [abs_of_nonneg hy.1.le]; exact hy.2.trans ((le_abs_self _).trans hz)
          · rw [uIoc_of_ge hi] at hy
            rw [abs_of_nonpos hy.2]; exact (neg_le_neg hy.1.le).trans ((neg_le_abs _).trans hz)
        rw [sgDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_exp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        simp [sq, Complex.mul_re, Complex.div_ofNat_re, Complex.add_re, Complex.mul_im]
        nlinarith only [sq_nonneg z.re, sq_abs y, pow_le_pow_left₀ (abs_nonneg y) hy' 2])
    simpa only [sub_zero] using hint.trans (mul_le_mul_of_nonneg_left (by simpa using hz) (by positivity))

private def sgCWeight (u G x ω : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((z-u)/G)^2) *
  sgCDF (2 * Complex.log z - (Real.log (4*Real.pi^2*x) : ℂ)) *
  Complex.exp ((ω : ℂ)*z*Complex.I)

private lemma sgCWeight_diff {z : ℂ} (hz : 0 < z.re) (u G x ω : ℝ) :
    DifferentiableAt ℂ (sgCWeight u G x ω) z := by
  have hl := Complex.differentiableAt_log (z := z) (Or.inl hz)
  unfold sgCWeight
  exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-((w-u)/G)^2)) z).mul
    ((sgCDF_diff _).comp z ((hl.const_mul 2).sub_const _))).mul (by fun_prop)

private lemma sgCWeight_norm {u G x ω t y : ℝ} (hG : 0 < G) (hy0 : 0 ≤ y) (hy : y ≤ G) :
    ‖sgCWeight u G x ω ((t : ℂ)+y*Complex.I)‖ ≤
      (Real.exp 1 * (1 + (1/(2*Real.sqrt Real.pi) * Real.exp ((2*Real.pi)^2/4)) * (2*Real.pi))) *
        Real.exp (-((t-u)/G)^2) * Real.exp (-ω*y) := by
  let z : ℂ := (t : ℂ)+y*Complex.I
  have hArg : |(2 * Complex.log z - (Real.log (4*Real.pi^2*x) : ℂ)).im| ≤ 2*Real.pi := by
    simpa [Complex.mul_im, abs_mul, Complex.log_im] using mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) zero_le_two
  have hsq : (y/G)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (div_nonneg hy0 hG.le) ((div_le_one hG).mpr hy) 2
    simpa using h
  have hre : (-(((t : ℂ)+y*Complex.I-u)/G)^2).re = -((t-u)/G)^2 + (y/G)^2 := by
    simp [sq, div_eq_mul_inv, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv]; ring
  have him : ((ω : ℂ)*((t : ℂ)+y*Complex.I)*Complex.I).re = -ω*y := by
    simp [Complex.mul_im]
  rw [sgCWeight, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre, him, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc _ ≤ (Real.exp (-((t-u)/G)^2) * Real.exp 1) *
      (1 + (1/(2*Real.sqrt Real.pi) * Real.exp ((2*Real.pi)^2/4)) * (2*Real.pi)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le)
          (sgCDF_strip hArg) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma sgRapid {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → Real.exp (-(c * T ^ η)) ≤ C * T ^ (-D) := by
  let n : ℕ := ⌈D/η⌉₊
  have hn : D ≤ η * (n : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  refine ⟨(n.factorial : ℝ) / c ^ n, by positivity, ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith only [hT]
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le (Real.rpow_nonneg hT0.le η)) n
  have he' : c ^ n * T ^ (η * (n : ℝ)) ≤ Real.exp (c * T ^ η) * n.factorial := by
    rw [Real.rpow_mul hT0.le, Real.rpow_natCast, ← mul_pow]
    exact (div_le_iff₀ (by positivity)).mp he
  have hTn := Real.rpow_le_rpow_of_exponent_le hT hn
  rw [Real.exp_neg, Real.rpow_neg hT0.le, ← div_eq_mul_inv, div_div, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [he', mul_le_mul_of_nonneg_left hTn (pow_nonneg hc.le n)]

private lemma sgFreq {T ε m h : ℝ} (hT : 1 ≤ T) (hm : 0 < m) (hh : 0 < h)
    (hcut : m / T ^ (7/8 : ℝ) * T ^ (ε/8) < h) :
    (1/2 : ℝ) * T ^ (min (ε/8) (7/8)) ≤ Real.log ((m+h)/m) * T ^ (7/8 : ℝ) := by
  let q := h/m
  let G := T ^ (7/8 : ℝ)
  have hT0 : 0 < T := by linarith only [hT]
  have hq : 0 < q := div_pos hh hm
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have heq : (m+h)/m = 1+q := by dsimp [q]; field_simp
  rw [heq]
  change _ ≤ Real.log (1+q)*G
  by_cases hq1 : q ≤ 1
  · have hlog : q/2 ≤ Real.log (1+q) := by
      refine le_trans ((le_div_iff₀ (by linarith only [hq] : 0 < q+2)).mpr ?_)
        (Real.le_log_one_add_of_nonneg hq.le)
      nlinarith only [mul_le_mul_of_nonneg_left hq1 hq.le, hq.le]
    have hcut' : T ^ (ε/8) ≤ q * G := by
      have hcut'' : m * T ^ (ε/8) / G < h := by exact lt_of_eq_of_lt (by dsimp [G]; ring) hcut
      have hh' := (div_lt_iff₀ hG).mp hcut''
      dsimp [q]; rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith only [hh']
    have h1 := (Real.rpow_le_rpow_of_exponent_le hT (min_le_left (ε/8) (7/8 : ℝ))).trans hcut'
    linarith only [h1, mul_le_mul_of_nonneg_right hlog hG.le]
  · have hlog : (1/2 : ℝ) ≤ Real.log (1+q) := by
      have h1 := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
      refine le_trans (b := Real.log (1+1)) (by linarith only [h1]) ?_
      exact Real.log_le_log (by norm_num) (by linarith only [not_le.mp hq1])
    exact mul_le_mul hlog (Real.rpow_le_rpow_of_exponent_le hT (min_le_right ..)) (by positivity)
      (by linarith only [hlog])

private lemma sgShift {a b u G x ω : ℝ} (ha : 0 < a) (hab : a ≤ b) (hG : 0 < G) (hω : 0 ≤ ω) :
    let M := Real.exp 1 * (1 + (1/(2*Real.sqrt Real.pi) * Real.exp ((2*Real.pi)^2/4)) * (2*Real.pi))
    ‖∫ t in a..b, sgCWeight u G x ω t‖ ≤
      M * Real.exp (-ω*G) * (b-a) +
      M * Real.exp (-((a-u)/G)^2) * G + M * Real.exp (-((b-u)/G)^2) * G := by
  intro M
  let F := sgCWeight u G x ω
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (⟨a,0⟩:ℂ) (⟨b,G⟩:ℂ)
    (fun z hz => (sgCWeight_diff (ha.trans_le (by
      have h := hz.1; change z.re ∈ uIcc a b at h; rw [uIcc_of_le hab] at h; exact h.1
      )) u G x ω).differentiableWithinAt)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hz
  let H := ∫ t in a..b, F ((t : ℂ) + G * Complex.I)
  let V (t : ℝ) := ∫ y in 0..G, F ((t : ℂ) + y * Complex.I)
  have hid : (∫ t in a..b, F t) = H + Complex.I * V a - Complex.I * V b := by
    dsimp [H,V]; linear_combination hz
  have hH : ‖H‖ ≤ M * Real.exp (-ω*G) * (b-a) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => F ((t : ℂ) + G * Complex.I)) (C := M * Real.exp (-ω*G)) (by
        intro t _
        have h := sgCWeight_norm (u := u) (x := x) (ω := ω) (t := t) hG hG.le le_rfl
        refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
    simpa [H, abs_of_nonneg (sub_nonneg.mpr hab)] using hb
  have hV (t : ℝ) : ‖V t‖ ≤ M * Real.exp (-((t-u)/G)^2) * G := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := G)
      (f := fun y : ℝ => F ((t : ℂ)+y*Complex.I)) (C := M * Real.exp (-((t-u)/G)^2)) (by
        intro y hy; rw [uIoc_of_le hG.le] at hy
        exact (sgCWeight_norm hG hy.1.le hy.2).trans (mul_le_of_le_one_right
          (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hω) hy.1.le))))
    simpa [V, abs_of_nonneg hG.le] using hb
  change ‖∫ t in a..b, F t‖ ≤ _
  rw [hid]
  refine (norm_sub_le ..).trans ?_
  have hN := norm_add_le H (Complex.I * V a)
  simp only [norm_mul, Complex.norm_I, one_mul] at hN ⊢
  linarith only [hN,hH,hV a,hV b]

private lemma sgEndpoint {T u t : ℝ} (hT : 0 < T) (hgap : T/8 ≤ |t-u|) :
    1/64 * T ^ (1/4 : ℝ) ≤ ((t-u)/T ^ (7/8 : ℝ))^2 := by
  have hG := Real.rpow_pos_of_pos hT (7/8 : ℝ)
  have h1 := div_le_div_of_nonneg_right hgap hG.le
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ T / 8 / T ^ (7/8 : ℝ)) h1 2
  rw [div_pow (|t-u|), sq_abs] at h2
  rw [div_pow (t-u)]
  refine le_trans (le_of_eq ?_) h2
  have hpow : T / T ^ (7/8 : ℝ) = T ^ (1/8 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_sub hT]; norm_num
  rw [show T / 8 / T ^ (7/8 : ℝ) = (T / T ^ (7/8 : ℝ))/8 by ring, hpow, div_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  norm_num; ring

private lemma sgCWeight_real {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (u G ω : ℝ) :
    sgCWeight u G x ω t =
      (Real.exp (-((t-u)/G)^2) : ℂ) * V0 1 t x * Complex.exp (((ω*t : ℝ) : ℂ)*Complex.I) := by
  rw [sgCWeight, V0_eq_gCDF ht hx, Real.log_div (by positivity) (by positivity),
    Real.log_pow, ← Complex.ofReal_log ht.le]
  have hlog : 2 * (Real.log t : ℂ) - (Real.log (4*Real.pi^2*x) : ℂ) =
      ((2 * Real.log t - Real.log (4*Real.pi^2*x) : ℝ) : ℂ) := by push_cast; ring
  rw [hlog, sgCDF_real]; push_cast; rfl

/-- Arbitrary-power frequency cutoff. Moving the contour up by one Gaussian
width gives exponential decay, avoiding a loss of power from rounding an IBP order. -/
theorem singleGauss_frequency_cutoff {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u m h x : ℝ}, 4 ≤ T → T/4 ≤ u → u ≤ 2*T →
      0 < m → 0 < h → 0 < x → m/T^(7/8 : ℝ)*T^(ε/8) < h →
      ‖∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8 : ℝ))^2) : ℂ) *
        V0 1 t x * (((m+h)/m : ℝ) : ℂ) ^ ((t : ℂ)*Complex.I)‖ ≤ C*T^(-D) := by
  let M := Real.exp 1 * (1 + (1/(2*Real.sqrt Real.pi) * Real.exp ((2*Real.pi)^2/4)) * (2*Real.pi))
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨A,hA,hfast⟩ := sgRapid (η := min (ε/8) (7/8)) (lt_min (by positivity) (by norm_num))
    (c := 1/2) (by norm_num) (D+1)
  obtain ⟨B,hB,hedge⟩ := sgRapid (η := 1/4) (by norm_num) (c := 1/64) (by norm_num) (D+1)
  refine ⟨M*(3*A+2*B), by positivity, ?_⟩
  intro T u m h x hT hu hu' hm hh hx hcut
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 : 0 < T := by linarith only [hT]
  let G := T ^ (7/8 : ℝ)
  let ω := Real.log ((m+h)/m)
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have hω : 0 ≤ ω := Real.log_nonneg ((le_div_iff₀ hm).mpr (by linarith only [hh]))
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  have hf := sgShift (a := T/8) (b := 3*T) (u := u) (x := x) (by positivity) hab hG hω
  have hcong : (∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/G)^2) : ℂ) * V0 1 t x *
      (((m+h)/m : ℝ) : ℂ)^((t:ℂ)*Complex.I)) = ∫ t in (T/8)..(3*T), sgCWeight u G x ω t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hab] at ht
    change (Real.exp (-((t-u)/G)^2) : ℂ) * V0 1 t x *
      (((m+h)/m : ℝ) : ℂ)^((t:ℂ)*Complex.I) = sgCWeight u G x ω t
    rw [sgCWeight_real (lt_of_lt_of_le (by positivity) ht.1) hx u G ω,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (add_pos hm hh) hm).ne'),
      ← Complex.ofReal_log (div_pos (add_pos hm hh) hm).le]
    dsimp [ω]; push_cast; ring
  rw [hcong]
  have ht := (Real.exp_le_exp.mpr (neg_le_neg (sgFreq hT1 hm hh hcut))).trans (hfast hT1)
  have htop : Real.exp (-ω*G) ≤ A*T^(-(D+1)) := by simpa [ω,G] using ht
  have hedge' (t : ℝ) (ht : T/8 ≤ |t-u|) : Real.exp (-((t-u)/G)^2) ≤ B*T^(-(D+1)) :=
    (Real.exp_le_exp.mpr (neg_le_neg (sgEndpoint hT0 ht))).trans (hedge hT1)
  have ha := hedge' (T/8) (by rw [abs_of_nonpos (by linarith only [hu,hT])]; linarith only [hu])
  have hb := hedge' (3*T) (by rw [abs_of_nonneg (by linarith only [hu',hT])]; linarith only [hu',hT])
  have hGT : G ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (7/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hpow : T^(-(D+1)) * T = T^(-D) := by
    conv_lhs => rhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]; congr 1; ring
  refine hf.trans ?_
  calc _ ≤ M*(A*T^(-(D+1)))*(3*T) + M*(B*T^(-(D+1)))*T + M*(B*T^(-(D+1)))*T := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left htop hM.le) (by linarith only [hT])
              (sub_nonneg.mpr hab) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left ha hM.le) hGT hG.le (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hb hM.le) hGT hG.le (by positivity)
    _ = _ := by rw [← hpow]; ring

private def sgXi (σ v : ℝ) := xiFac ((σ : ℂ)+(v : ℂ)*Complex.I)

private lemma sgXi_cont {σ : ℝ} (hσ : 0 < σ) : Continuous (sgXi σ) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (differentiableAt_xiFac (z := (σ : ℂ)+(v : ℂ)*Complex.I) (by simpa using hσ)).continuousAt.comp
    (f := fun t : ℝ => (σ : ℂ)+(t : ℂ)*Complex.I) (by fun_prop)

private lemma sgXi_bound : ∃ A : ℝ, 0 < A ∧ ∀ v, ‖sgXi (3/2) v‖ ≤ A := by
  obtain ⟨B,hB,h⟩ := xiFac_vertical_strip_upper (σ₁ := 3/2) (σ₂ := 3/2) (by norm_num) le_rfl
  obtain ⟨C,hC,hc⟩ := sgRapid (η := 1) zero_lt_one (c := Real.pi/4) (by positivity) 3
  refine ⟨B * (8*(C+1)), by positivity, ?_⟩
  intro v
  refine (h (t := v) (left_mem_Icc.mpr le_rfl)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  let r := |v|
  have hr : 0 ≤ r := abs_nonneg _
  have hp : (1+r)^((3/2:ℝ)/2+3/2) ≤ (1+r)^ (3:ℕ) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hr]); norm_num
  change Real.exp (-(Real.pi/4)*r) * (1+r)^((3/2:ℝ)/2+3/2) ≤ _
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_
  by_cases h1 : 1 ≤ r
  · have h2' : Real.exp (-(Real.pi/4)*r) ≤ C/(r^3) := by
      simpa [Real.rpow_neg hr, div_eq_mul_inv, Real.rpow_ofNat] using hc h1
    have h3 := pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ 1+r) (by linarith only [h1] : 1+r ≤ 2*r) 3
    refine (mul_le_mul h2' h3 (by positivity) (by positivity)).trans ?_
    have hr' : r ≠ 0 := by linarith only [h1]
    rw [mul_pow]; field_simp [hr']; nlinarith only [pow_pos (lt_of_lt_of_le zero_lt_one h1) 3]
  · have h3 := pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ 1+r) (by linarith only [not_le.mp h1] : 1+r ≤ 2) 3
    refine (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr))
      h3 (by positivity) zero_le_one).trans ?_
    linarith only [hC]

private def sgDen (t : ℝ) : ℂ := sgXi (1/2) t ^ 2 * sgXi (1/2) (-t) ^ 2

private lemma sgDen_ne (t : ℝ) : sgDen t ≠ 0 := by
  have h (y : ℝ) : sgXi (1/2) y ≠ 0 := xiFac_ne_zero_of_re_pos
    (by simp) (fun h => by have := congrArg Complex.re h; norm_num at this)
  exact mul_ne_zero (pow_ne_zero _ (h _)) (pow_ne_zero _ (h _))

private lemma sgG4_repr (t v : ℝ) : G4 t (1+(v : ℂ)*Complex.I) =
    sgXi (3/2) (t+v)^2 * sgXi (3/2) (v-t)^2 * (sgDen t)⁻¹ := by
  have h1 : (1/2 : ℂ) + (t : ℂ)*Complex.I + (1+(v : ℂ)*Complex.I) =
      ((3/2 : ℝ):ℂ) + ((t+v : ℝ):ℂ)*Complex.I := by push_cast; ring
  have h2 : (1/2 : ℂ) - (t : ℂ)*Complex.I + (1+(v : ℂ)*Complex.I) =
      ((3/2 : ℝ):ℂ) + ((v-t : ℝ):ℂ)*Complex.I := by push_cast; ring
  have h3 : (1/2 : ℂ) - (t : ℂ)*Complex.I = ((1/2 : ℝ):ℂ) + ((-t : ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [G4, h1, h2, h3, div_eq_mul_inv]; unfold sgXi sgDen; norm_num [sgXi]

private lemma sgGBound (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ v : ℝ,
    ‖G4 t (1+(v : ℂ)*Complex.I)‖ ≤ C := by
  obtain ⟨A,hA,hξ⟩ := sgXi_bound
  have hden : Continuous (fun t => (sgDen t)⁻¹) :=
    (((sgXi_cont (by norm_num : (0:ℝ)<1/2)).pow 2).mul
      (((sgXi_cont (by norm_num : (0:ℝ)<1/2)).comp continuous_neg).pow 2)).inv₀ sgDen_ne
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hden.continuousOn
  refine ⟨(A^2*A^2) * (max B 0 + 1), by positivity, ?_⟩
  intro t ht v
  rw [sgG4_repr, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hξ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hξ _) 2) (by positivity) (by positivity))
    ((hB t ht).trans (by linarith only [le_max_left B 0])) (norm_nonneg _) (by positivity)

private def sgLine (v : ℝ) : ℂ := 1+(v : ℂ)*Complex.I

private def sgIntegrand (t x v : ℝ) :=
  G4 t (sgLine v) * Complex.exp (sgLine v ^ 2) * (x : ℂ)^(-sgLine v) / sgLine v

private lemma sgIntegrand_bound {C t x v : ℝ} (hx : 0 < x) (h : ‖G4 t (sgLine v)‖ ≤ C) :
    ‖sgIntegrand t x v‖ ≤ (C * Real.exp 1 / x) * Real.exp (-v^2) := by
  have hw : 1 ≤ ‖sgLine v‖ := by
    simpa [sgLine] using Complex.re_le_norm (sgLine v)
  have he : (sgLine v ^ 2).re = 1-v^2 := by simp [sgLine,sq,Complex.mul_re]
  rw [sgIntegrand, norm_div, norm_mul, norm_mul, Complex.norm_exp, he, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hr : (-sgLine v).re = -1 := by simp [sgLine]
  rw [hr, Real.rpow_neg_one, sub_eq_add_neg, Real.exp_add]
  refine (div_le_self (by positivity) hw).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)).trans_eq (by ring)

private lemma sgIntegrand_joint (x : ℝ) (hx : 0 < x) :
    Continuous (fun p : ℝ × ℝ => sgIntegrand p.1 x p.2) := by
  have hw : Continuous (fun p : ℝ × ℝ => sgLine p.2) := by unfold sgLine; fun_prop
  have hw0 (p : ℝ × ℝ) : sgLine p.2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [sgLine] at this
  have hden : Continuous (fun t => (sgDen t)⁻¹) :=
    (((sgXi_cont (by norm_num : (0:ℝ)<1/2)).pow 2).mul
      (((sgXi_cont (by norm_num : (0:ℝ)<1/2)).comp continuous_neg).pow 2)).inv₀ sgDen_ne
  have hξ := sgXi_cont (by norm_num : (0:ℝ)<3/2)
  have hG : Continuous (fun p : ℝ × ℝ => G4 p.1 (sgLine p.2)) := by
    simp only [sgLine, sgG4_repr]
    exact (((hξ.comp (continuous_fst.add continuous_snd)).pow 2).mul
      ((hξ.comp (continuous_snd.sub continuous_fst)).pow 2)).mul (hden.comp continuous_fst)
  exact ((hG.mul (Complex.continuous_exp.comp (hw.pow 2))).mul
    (Continuous.const_cpow hw.neg (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).div hw hw0

private lemma sgV4compact (a b : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 < x →
      ContinuousOn (fun t => V4 1 t x) (Icc a b) ∧ ∀ t ∈ Icc a b, ‖V4 1 t x‖ ≤ R/x := by
  obtain ⟨C,hC,hbd⟩ := sgGBound a b
  let g (v : ℝ) := Real.exp (-v^2)
  have hg : Integrable g := by simpa [g] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hI : 0 ≤ ∫ v, g v := integral_nonneg fun _ => (Real.exp_pos _).le
  let k : ℂ := 1/((2*Real.pi : ℝ):ℂ)
  refine ⟨(‖k‖+1) * (C*Real.exp 1) * ((∫ v, g v)+1), by positivity, ?_⟩
  intro x hx
  have hdom (t) (ht : t ∈ Icc a b) (v) : ‖sgIntegrand t x v‖ ≤ (C*Real.exp 1/x)*g v :=
    sgIntegrand_bound hx (hbd t ht v)
  have hcont := sgIntegrand_joint x hx
  have heq (t) : V4 1 t x = k * ∫ v, sgIntegrand t x v := by
    simp only [V4, Complex.ofReal_one, k, sgIntegrand, sgLine]
  constructor
  · simp_rw [heq]
    refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated
      (bound := fun v => (C*Real.exp 1/x)*g v) ?_ ?_ (hg.const_mul _) ?_)
    · exact fun t _ => (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact fun t ht => Eventually.of_forall (hdom t ht)
    · exact Eventually.of_forall fun v => (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro t ht; rw [heq, norm_mul]
    have h := norm_integral_le_of_norm_le (hg.const_mul (C*Real.exp 1/x)) (Eventually.of_forall (hdom t ht))
    rw [integral_const_mul] at h
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    calc _ ≤ (‖k‖+1) * ((C*Real.exp 1/x) * ((∫ v, g v)+1)) := by
               gcongr <;> linarith
      _ = _ := by ring

private lemma sgCompact (a b : ℝ) :
    ∃ R : ℝ, 0 < R ∧ (∀ p, ContinuousOn (singleGaussTerm p) (Icc a b)) ∧
      ∀ p t, t ∈ Icc a b → ‖singleGaussTerm p t‖ ≤ R * sgWeight p := by
  obtain ⟨R,hR,h⟩ := sgV4compact a b
  exact ⟨R, hR, fun p => sgContinuous p (fun x hx => (h x hx).1),
    fun p t ht => sgExtract hR.le (fun hx => (h _ hx).2 t ht)⟩

/-- Local uniform absolute convergence on every compact time interval, including
the bounded-height portion `T/8 < 2`. -/
theorem singleGauss_uniform_series_compact (a b : ℝ) :
    TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) => fun t => ∑ p ∈ s, singleGaussTerm p t)
      (fun t => ∑' p, singleGaussTerm p t) atTop (Icc a b) := by
  obtain ⟨R,_,_,h⟩ := sgCompact a b
  exact tendstoUniformlyOn_tsum (sgWeight_summable.mul_left R) h

theorem singleGauss_integral_swap {a b : ℝ} (hab : a ≤ b)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Icc a b)) :
    (∫ t in a..b, W t * offDiagSum t) = 4 * (∑' h : ℕ, if h = 0 then (0 : ℂ)
      else ∑' m : ℕ, if m = 0 then (0 : ℂ) else
        ∫ t in a..b, (W t : ℂ) * offDiagTerm t m h).re := by
  obtain ⟨R,_,hc,h⟩ := sgCompact a b
  exact sgIntegralSwap hab hc h hW

private lemma sgSmallT :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u : ℝ}, 4 ≤ T → T ≤ 32 →
      |∫ t in (T/8)..(3*T), Real.exp (-((t-u)/T^(7/8 : ℝ))^2) * offDiagSum t| ≤ C := by
  obtain ⟨R,hR,_,hbd⟩ := sgCompact 0 96
  let S := ∑' p, sgWeight p
  have hS : 0 ≤ S := tsum_nonneg sgWeight_nonneg
  refine ⟨96*4*R*(S+1), by positivity, ?_⟩
  intro T u hT hT'
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := T/8) (b := 3*T)
    (f := fun t => Real.exp (-((t-u)/T^(7/8 : ℝ))^2)*offDiagSum t) (C := 4*(R*S)) (by
      intro t ht; rw [uIoc_of_le hab] at ht
      have hI : t ∈ Icc (0:ℝ) 96 := ⟨by linarith only [ht.1,hT], by linarith only [ht.2,hT']⟩
      have hle (p) := hbd p t hI
      have hs := sgWeight_summable.mul_left R
      have hf := Summable.of_norm_bounded hs hle
      have hN := (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hle hs)
      rw [tsum_mul_left, sgTsumSwap hf] at hN
      have he (h : ℕ) : (∑' m, singleGaussTerm (m,h) t) = if h=0 then (0:ℂ) else
          ∑' m : ℕ, if m=0 then 0 else offDiagTerm t m h := by by_cases hh : h=0 <;> simp [singleGaussTerm,hh]
      simp only [he] at hN
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans ?_
      rw [offDiagSum, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hN) (by norm_num))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  refine hint.trans ?_
  have hL : 3*T-T/8 ≤ 96 := by linarith only [hT,hT']
  nlinarith only [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4*(R*S)), hR]

/-- The finite hyperbolic box intersected with the low-frequency cone. -/
def singleGaussRange (T ε : ℝ) : Finset (ℕ × ℕ) :=
  let N := ⌊T^(2+ε/4)⌋₊
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p =>
    ((p.1*(p.1+p.2) : ℕ):ℝ) ≤ T^(2+ε/4) ∧ (p.2:ℝ) ≤ (p.1:ℝ)/T^(7/8:ℝ)*T^(ε/8)

theorem mem_singleGaussRange {T ε : ℝ} {m h : ℕ} :
    (m,h) ∈ singleGaussRange T ε ↔ 1 ≤ m ∧ 1 ≤ h ∧
      ((m*(m+h) : ℕ):ℝ) ≤ T^(2+ε/4) ∧ (h:ℝ) ≤ (m:ℝ)/T^(7/8:ℝ)*T^(ε/8) := by
  simp only [singleGaussRange, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm,_⟩,⟨hh,_⟩⟩,hb⟩; exact ⟨hm,hh,hb⟩
  · rintro ⟨hm,hh,hx,hf⟩
    have h' : m+h ≤ m*(m+h) := by nlinarith only [Nat.mul_le_mul_right (m+h) hm]
    have hN := (Nat.le_floor hx)
    exact ⟨⟨⟨hm, by omega⟩, ⟨hh, by omega⟩⟩,hx,hf⟩

def singleGaussModelIntegral (T u : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1=0 ∨ p.2=0 then 0 else
    ∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8:ℝ))^2) : ℂ) * offDiagTerm0 t p.1 p.2

private lemma sgModelFactor {p : ℕ × ℕ} (hz : ¬ (p.1=0 ∨ p.2=0)) (T u : ℝ) :
    ‖singleGaussModelIntegral T u p‖ = sgWeight p * sgX p *
      ‖∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ) * V0 1 t (sgX p) *
        (((((p.1+p.2 : ℕ):ℝ)/(p.1:ℝ)):ℝ):ℂ)^((t:ℂ)*Complex.I)‖ := by
  have hx : 0 < sgX p := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [singleGaussModelIntegral, ite_eq_right hz]
  let c : ℂ := ((p.1.divisors.card*(p.1+p.2).divisors.card : ℕ):ℂ)/(Real.sqrt (sgX p):ℂ)
  have hc : ‖c‖ = sgWeight p * sgX p := by
    dsimp [c]; rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), sgWeight, ite_eq_right hz, Real.sqrt_eq_rpow,
      show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add hx, Real.rpow_one]
    field_simp [hx.ne', (Real.rpow_pos_of_pos hx (1/2)).ne']
  rw [← hc, ← norm_mul, ← intervalIntegral.integral_const_mul]
  congr 1; apply intervalIntegral.integral_congr; intro t _
  dsimp only [offDiagTerm0, c, sgX]; ring

private lemma sgModelDiscard {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u : ℝ}, 16 ≤ T → T/4 ≤ u → u ≤ 2*T →
      ∀ p ∉ singleGaussRange T ε,
        ‖singleGaussModelIntegral T u p‖ ≤ C*T^(-2:ℝ)*sgWeight p := by
  obtain ⟨K,hK,htail⟩ := sgKernelTail ε hε
  obtain ⟨A,hA,hfast⟩ := singleGauss_frequency_cutoff hε (4+ε/4)
  refine ⟨3*K+A, by positivity, ?_⟩
  intro T u hT hu hu' p hnot
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 : 0 < T := by linarith only [hT]
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  have hw := sgWeight_nonneg p
  by_cases hz : p.1=0 ∨ p.2=0
  · simp [singleGaussModelIntegral,sgWeight,hz]
  have hm : 0 < (p.1:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < (p.2:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < ((p.1+p.2 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < sgX p := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [sgModelFactor hz]
  by_cases hbox : sgX p ≤ T^(2+ε/4)
  · have hf : (p.1:ℝ)/T^(7/8:ℝ)*T^(ε/8) < (p.2:ℝ) := by
      by_contra! h
      exact hnot (mem_singleGaussRange.mpr ⟨by omega,by omega,hbox,h⟩)
    have h := hfast (by linarith only [hT] : 4 ≤ T) hu hu' hm hh hx hf
    rw [← Nat.cast_add] at h
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hbox hw) h (norm_nonneg _) (by positivity)).trans ?_
    have he : T^(2+ε/4) * T^(-(4+ε/4)) = T^(-2:ℝ) := by rw [← Real.rpow_add hT0]; congr 1; ring
    calc _ = A * T^(-2:ℝ) * sgWeight p := by rw [← he]; ring
      _ ≤ _ := by gcongr; linarith only [hK]
  · have hkernel (t : ℝ) (ht : t ∈ uIoc (T/8) (3*T)) := by
      rw [uIoc_of_le hab] at ht
      exact (le_max_right ..).trans (htail hT1 (by linarith only [hT,ht.1] : 2 ≤ t) ht.2 (lt_of_not_ge hbox))
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T/8) (b := 3*T)
      (f := fun t => (Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ) * V0 1 t (sgX p) *
        (((((p.1+p.2 : ℕ):ℝ)/(p.1:ℝ)):ℝ):ℂ)^((t:ℂ)*Complex.I))
      (C := K*T^(-5:ℝ)/sgX p) (by
        intro t ht; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn hm)]
        simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
          (hkernel t ht))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
    refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hw hx.le)).trans ?_
    have he : T^(-5:ℝ)*T = T^(-4:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT0]; norm_num
    calc _ ≤ sgWeight p*sgX p*((K*T^(-5:ℝ)/sgX p)*(3*T)) := by gcongr; linarith only [hT]
      _ = (3*K)*T^(-4:ℝ)*sgWeight p := by rw [← he]; field_simp [hx.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hw
        exact mul_le_mul (by linarith only [hA]) (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
          (by positivity) (by positivity)

/-- The integrated sum outside the finite range has absolute size `O(T⁻²)`. -/
theorem singleGauss_model_finite_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u : ℝ}, 16 ≤ T → T/4 ≤ u → u ≤ 2*T →
      ‖(∑' p, singleGaussModelIntegral T u p) -
        ∑ p ∈ singleGaussRange T ε, singleGaussModelIntegral T u p‖ ≤ C*T^(-2:ℝ) := by
  obtain ⟨K,hK,h⟩ := sgModelDiscard hε
  let S := ∑' p, sgWeight p
  have hS : 0 ≤ S := tsum_nonneg sgWeight_nonneg
  refine ⟨K*(S+1), by positivity, ?_⟩
  intro T u hT hu hu'
  let f := singleGaussModelIntegral T u
  let s := singleGaussRange T ε
  let e (p) := if p ∈ s then f p else 0
  let d (p) := f p - e p
  have hT0 : 0 < T := by linarith only [hT]
  have he : HasSum e (∑ p ∈ s, f p) := by
    have h' : HasSum e (∑ p ∈ s, e p) := hasSum_sum_of_ne_finset_zero fun p hp => by simp [e,hp]
    exact (Finset.sum_congr rfl fun p hp => by simp [e,hp] : (∑ p ∈ s, e p) = ∑ p ∈ s, f p) ▸ h'
  have hs := sgWeight_summable.mul_left (K*T^(-2:ℝ))
  have hdle (p) : ‖d p‖ ≤ K*T^(-2:ℝ)*sgWeight p := by
    by_cases hp : p ∈ s
    · simp [d,e,hp]; exact mul_nonneg (by positivity) (sgWeight_nonneg _)
    · simpa [d,e,hp,f] using h hT hu hu' p hp
  have hd := Summable.of_norm_bounded hs hdle
  have hid : (∑' p, f p) = (∑' p, d p) + ∑ p ∈ s, f p := by
    rw [← he.tsum_eq, ← hd.tsum_add he.summable]
    exact tsum_congr fun p => (sub_add_cancel _ _).symm
  change ‖(∑' p, f p) - ∑ p ∈ s, f p‖ ≤ _
  rw [hid, add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm hd.norm).trans ((hd.norm.tsum_le_tsum hdle hs).trans ?_)
  rw [tsum_mul_left]; change K*T^(-2:ℝ)*S ≤ _
  nlinarith only [mul_nonneg hK.le (Real.rpow_nonneg hT0.le (-2))]

theorem singleGauss_finite_reduction {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      |(∫ t in (T/8)..(3*T), Real.exp (-((t-u)/T^(7/8:ℝ))^2)*offDiagSum t) -
        4*(∑ p ∈ singleGaussRange T ε, singleGaussModelIntegral T u p).re| ≤ C*T^(1/2:ℝ) := by
  obtain ⟨A,hA,hrep⟩ := singleGauss_integral_replacement
  obtain ⟨B,hB,hrem⟩ := singleGauss_model_finite_error hε
  refine ⟨A+4*B, by positivity, ?_⟩
  intro T u hT hu hu'
  let W (t : ℝ) := Real.exp (-((t-u)/T^(7/8:ℝ))^2)
  have hW : Continuous W := by unfold W; fun_prop
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  have hinc : Icc (T/8) (3*T) ⊆ Ici 2 := fun t ht => by
    change 2 ≤ t; linarith only [ht.1,hT]
  have hi {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 2)) :
      IntervalIntegrable (fun t => W t*f t) volume (T/8) (3*T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hW.continuousOn.mul (hc.mono hinc)).integrableOn_Icc)
  have he := hrep T u hT
  change |∫ t in (T/8)..(3*T), W t*(offDiagSum t-offDiagSum0 t)| ≤ _ at he
  simp_rw [mul_sub] at he
  rw [intervalIntegral.integral_sub (hi continuousOn_offDiagSum) (hi continuousOn_offDiagSum0)] at he
  have h0 := integral_mul_offDiagSum0_eq_tsum (by linarith only [hT] : 2 ≤ T/8) hab hW.continuousOn
  change (∫ t in (T/8)..(3*T), W t*offDiagSum0 t) = 4*(∑' p, singleGaussModelIntegral T u p).re at h0
  rw [h0] at he
  have hD := ((Complex.abs_re_le_norm _).trans (hrem (by linarith only [hT]) hu hu'))
  rw [Complex.sub_re] at hD
  have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hT] : 1 ≤ T) (by norm_num : (-2:ℝ) ≤ 1/2)
  rw [abs_le] at he hD ⊢
  change _ ≤ (∫ t in (T/8)..(3*T), W t*offDiagSum t) - _ ∧ _ ≤ _
  constructor <;> nlinarith only [he.1,he.2,hD.1,hD.2,mul_le_mul_of_nonneg_left hpow hB.le]

/-- Final bridge: only the oscillatory shifted-divisor estimate on surviving pairs
is needed. No hypothesis is needed for bounded `T`, for the contour tails, or for
frequencies outside the cone. -/
theorem singleGauss_offDiag_of_finite {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      |(∑ p ∈ singleGaussRange T ε, singleGaussModelIntegral T u p).re| ≤ B*T^(7/8:ℝ)*T^ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 4 ≤ T → T/4 ≤ u → u ≤ 2*T →
      |∫ t in (T/8)..(3*T), Real.exp (-((t-u)/T^(7/8:ℝ))^2)*offDiagSum t| ≤ C*T^(7/8:ℝ)*T^ε := by
  obtain ⟨A,hA,h⟩ := singleGauss_finite_reduction hε
  obtain ⟨E,hE,hsmall⟩ := sgSmallT
  refine ⟨A+4*B+E, by positivity, ?_⟩
  intro T u hT hu hu'
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hG := Real.one_le_rpow hT1 (by norm_num : (0:ℝ) ≤ 7/8)
  have hP := Real.one_le_rpow hT1 hε.le
  by_cases h32 : 32 ≤ T
  · have hF := hfinite h32 hu hu'
    have hR := (h h32 hu hu').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1/2:ℝ) ≤ 7/8)) hA.le)
    rw [abs_le] at hF hR ⊢
    have hA' := le_mul_of_one_le_right (mul_nonneg hA.le (zero_le_one.trans hG)) hP
    have hE' : 0 ≤ E*T^(7/8:ℝ)*T^ε := by positivity
    constructor <;> nlinarith only [hF.1,hF.2,hR.1,hR.2,hA',hE']
  · refine (hsmall hT (le_of_not_ge h32)).trans ?_
    exact ((by linarith only [hA,hB] : E ≤ A+4*B+E).trans
      (le_mul_of_one_le_right (by positivity) hG)).trans (le_mul_of_one_le_right (by positivity) hP)

private def sgWin (T G t : ℝ) :=
  1/(Real.sqrt Real.pi*G) * ∫ u in (T/2)..T, Real.exp (-((t-u)/G)^2)

private lemma sgWin_cont (T G : ℝ) : Continuous (sgWin T G) := by
  unfold sgWin
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro t
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous
      (fun u : ℝ => Real.exp (-((x-u)/G)^2))).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun u _ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u _ => (by fun_prop : Continuous
      (fun s : ℝ => Real.exp (-((s-u)/G)^2))).continuousAt.tendsto

/-- Enlarging the time interval after swapping costs `O(T⁻⁴)` for any polynomially
bounded amplitude. The growth assumption is essential; continuity alone cannot suffice.
The constant depends only on the indicated growth exponent and coefficient. -/
theorem singleGauss_window_extended (d : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 4 ≤ T → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Icc (T/8) (3*T)) → (∀ t ∈ Icc (T/8) (3*T), |f t| ≤ B*T^d) →
      let G := T^(7/8:ℝ)
      |(∫ t in (T/4)..(2*T), ((1/(Real.sqrt Real.pi*G)) *
          ∫ u in (T/2)..T, Real.exp (-((t-u)/G)^2)) * f t) -
        (1/(Real.sqrt Real.pi*G)) *
          ∫ u in (T/2)..T, ∫ t in (T/8)..(3*T), Real.exp (-((t-u)/G)^2)*f t| ≤ C*T^(-4:ℝ) := by
  obtain ⟨A,hA,hfast⟩ := sgRapid (η := 1/4) (by norm_num) (c := 1/64) (by norm_num) (d+6)
  let k := 1/Real.sqrt Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨6*k*A*(B+1), by positivity, ?_⟩
  intro T hT f hf hbd G
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 : 0 < T := by linarith only [hT]
  have hG1 : 1 ≤ G := Real.one_le_rpow hT1 (by norm_num)
  have hG0 := zero_lt_one.trans_le hG1
  have hAB : T/2 ≤ T := by linarith only [hT]
  have he := singleGauss_window_swap (G := G) hAB (by linarith only [hT] : T/8 ≤ 3*T) hf
  rw [← he]
  let F (t : ℝ) := sgWin T G t * f t
  change |(∫ t in (T/4)..(2*T), F t) - ∫ t in (T/8)..(3*T), F t| ≤ _
  have hcont : ContinuousOn F (Icc (T/8) (3*T)) := (sgWin_cont T G).continuousOn.mul hf
  have hi {a b : ℝ} (hab : a ≤ b) (ha : T/8 ≤ a) (hb : b ≤ 3*T) : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hcont.mono (Icc_subset_Icc ha hb)).integrableOn_Icc)
  have i₁ := hi (by linarith only [hT] : T/8 ≤ T/4) le_rfl (by linarith only [hT])
  have i₂ := hi (by linarith only [hT] : T/4 ≤ 2*T) (by linarith only [hT]) (by linarith only [hT])
  have i₃ := hi (by linarith only [hT] : 2*T ≤ 3*T) (by linarith only [hT]) le_rfl
  have split₁ := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
  have split₂ := intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃
  have hnorm : 1/(Real.sqrt Real.pi*G) ≤ k := by
    change 1 / _ ≤ 1 / _
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hG1)
  have hpt {t : ℝ} (ht : t ∈ Icc (T/8) (3*T))
      (hgap : ∀ u ∈ Ioc (T/2) T, T/8 ≤ |t-u|) : |F t| ≤ k*(A*T^(-(d+6))*T)*(B*T^d) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T/2) (b := T)
      (f := fun u => Real.exp (-((t-u)/G)^2)) (C := A*T^(-(d+6))) (by
        intro u hu; rw [uIoc_of_le hAB] at hu
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (Real.exp_le_exp.mpr (neg_le_neg (sgEndpoint hT0 (hgap u hu)))).trans (hfast hT1))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at h
    dsimp only [F,sgWin]
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1 / (Real.sqrt Real.pi * G))]
    exact mul_le_mul (mul_le_mul hnorm (h.trans (mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity)))
      (abs_nonneg _) hk.le) (hbd t ht) (abs_nonneg _) (by positivity)
  have hEdge {a b : ℝ} (hab : a ≤ b) (ha : T/8 ≤ a) (hb : b ≤ 3*T)
      (hgap : ∀ t ∈ Ioc a b, ∀ u ∈ Ioc (T/2) T, T/8 ≤ |t-u|) :
      |∫ t in a..b, F t| ≤ 3*k*A*B*T^(-4:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := F)
      (C := k*(A*T^(-(d+6))*T)*(B*T^d)) (by
        intro t ht; rw [uIoc_of_le hab] at ht
        exact hpt ⟨ha.trans ht.1.le, ht.2.trans hb⟩ (hgap t ht))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hT] : b-a ≤ 3*T) (by positivity)).trans_eq ?_)
    have hp : T^(-(d+6))*T^d*T^2 = T^(-4:ℝ) := by
      rw [← Real.rpow_add hT0, ← Real.rpow_two, ← Real.rpow_add hT0]; congr 1; ring
    rw [← hp]; ring
  have h₁ := hEdge (a := T/8) (b := T/4) (by linarith only [hT]) le_rfl (by linarith only [hT])
    (fun t ht u hu => by rw [abs_of_nonpos (by linarith only [ht.2,hu.1,hT])]; linarith only [ht.2,hu.1,hT])
  have h₃ := hEdge (a := 2*T) (b := 3*T) (by linarith only [hT]) (by linarith only [hT]) le_rfl
    (fun t ht u hu => by rw [abs_of_nonneg (by linarith only [ht.1,hu.2,hT])]; linarith only [ht.1,hu.2,hT])
  rw [abs_le] at h₁ h₃ ⊢
  have hpos : 0 ≤ k*A*T^(-4:ℝ) := by positivity
  constructor <;> nlinarith only [h₁.1,h₁.2,h₃.1,h₃.2,split₁,split₂,hpos]

private lemma sgWeil_size {T δ M h : ℝ} (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hMT : M ≤ T^(1+δ)) (hh : 1 ≤ h) (hH : h ≤ M/T^(7/8:ℝ)*T^δ) :
    max (T^(7/8:ℝ)) (M/h) * (1+T*h/M) ≤ 2*T^(1+δ) := by
  have hT0 := zero_lt_one.trans_le hT
  let G := T^(7/8:ℝ)
  have hG := Real.rpow_pos_of_pos hT0 (7/8:ℝ)
  have hG' : G ≤ T := (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (7/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hp : T*T^δ = T^(1+δ) := by rw [Real.rpow_add hT0, Real.rpow_one]
  have hT' : T ≤ T^(1+δ) := by rw [← hp]; exact le_mul_of_one_le_right hT0.le (Real.one_le_rpow hT hδ)
  have hGM : G*h ≤ M*T^δ := by
    change h ≤ M/G*T^δ at hH
    rw [div_mul_eq_mul_div, le_div_iff₀ hG] at hH
    linarith only [hH]
  have h1 : G*(T*h/M) ≤ T^(1+δ) := by
    rw [← hp, ← mul_div_assoc, div_le_iff₀ hM]
    nlinarith only [mul_le_mul_of_nonneg_left hGM hT0.le]
  have hh0 := zero_lt_one.trans_le hh
  have h2 : (M/h)*(T*h/M) = T := by field_simp [hM.ne',hh0.ne']
  have h3 : M/h ≤ T^(1+δ) := (div_le_self hM.le hh).trans hMT
  have hnn : 0 ≤ 1+T*h/M := by positivity
  rw [max_mul_of_nonneg _ _ hnn]
  apply max_le
  · change G*(1+T*h/M) ≤ _
    nlinarith only [hG'.trans hT',h1]
  · rw [mul_add,mul_one,h2]; linarith only [h3,hT']

/-- Sum a `θ=1/4` Weil error over the shifts of one dyadic block. The two
amplitude choices are `G` (single Gaussian) and `M/h` (one window IBP). -/
theorem singleGauss_weil_block {T δ M C : ℝ} (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hM : 0 < M) (hMT : M ≤ T^(1+δ)) (hC : 0 ≤ C) (H : Finset ℕ)
    (hshift : ∀ h ∈ H, 1 ≤ h ∧ (h:ℝ) ≤ M/T^(7/8:ℝ)*T^δ)
    (E : ℕ → ℂ) (hweil : ∀ h ∈ H, ‖E h‖ ≤ C * max (T^(7/8:ℝ)) (M/(h:ℝ)) *
      M^(-(1/4:ℝ)+δ) * (1+T*(h:ℝ)/M)) :
    ‖∑ h ∈ H, E h‖ ≤ 2*C*T^((7/8:ℝ)+5*δ) := by
  have hT0 := zero_lt_one.trans_le hT
  let L := M/T^(7/8:ℝ)*T^δ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsub : H ⊆ Finset.Icc 1 ⌊L⌋₊ := fun h hh => Finset.mem_Icc.mpr
    ⟨(hshift h hh).1,Nat.le_floor (hshift h hh).2⟩
  have hcard : (H.card:ℝ) ≤ L := by
    refine le_trans ?_ (Nat.floor_le hL)
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hterm (h : ℕ) (hh : h ∈ H) : ‖E h‖ ≤ C * M^(-(1/4:ℝ)+δ) * (2*T^(1+δ)) := by
    have h' := sgWeil_size hT hδ hM hMT (by exact_mod_cast (hshift h hh).1) (hshift h hh).2
    exact (hweil h hh).trans (by
      calc _ = C * M^(-(1/4:ℝ)+δ) * (max (T^(7/8:ℝ)) (M/(h:ℝ)) * (1+T*(h:ℝ)/M)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity))
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  refine (norm_sum_le ..).trans (hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_))
  have hmp : M * M^(-(1/4:ℝ)+δ) = M^(3/4+δ) := by
    conv_lhs => lhs; rw [← Real.rpow_one M]
    rw [← Real.rpow_add hM]; congr 1; ring
  have hpow : M^(3/4+δ) ≤ T^(3/4+3*δ) := by
    refine (Real.rpow_le_rpow hM.le hMT (by linarith only [hδ])).trans ?_
    rw [← Real.rpow_mul hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT
    nlinarith only [mul_le_mul_of_nonneg_left hδ' hδ, hδ]
  have Hpow : T^(3/4+3*δ)*T^δ*T^(1+δ)/T^(7/8:ℝ) = T^((7/8:ℝ)+5*δ) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_sub hT0]; congr 1; ring
  calc _ = 2*C*((M*M^(-(1/4:ℝ)+δ))*T^δ*T^(1+δ)/T^(7/8:ℝ)) := by dsimp [L]; ring
    _ ≤ 2*C*(T^(3/4+3*δ)*T^δ*T^(1+δ)/T^(7/8:ℝ)) := by rw [hmp]; gcongr
    _ = _ := by rw [Hpow]

/-- Summing the dyadic Weil errors costs only the dyadic-count factor `T^δ`.
The hypotheses are directly on individual, center-integrated shifted-divisor
errors, not on their sum. -/
theorem singleGauss_weil_dyads {ι : Type*} {T δ C L : ℝ} (hT : 1 ≤ T)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hC : 0 ≤ C) (J : Finset ι) (M : ι → ℝ)
    (H : ι → Finset ℕ) (E : ι → ℕ → ℂ) (hcard : (J.card:ℝ) ≤ L*T^δ)
    (hM : ∀ j ∈ J, 0 < M j ∧ M j ≤ T^(1+δ))
    (hh : ∀ j ∈ J, ∀ h ∈ H j, 1 ≤ h ∧ (h:ℝ) ≤ M j/T^(7/8:ℝ)*T^δ)
    (hweil : ∀ j ∈ J, ∀ h ∈ H j,
      ‖E j h‖ ≤ C*max (T^(7/8:ℝ)) (M j/(h:ℝ))*(M j)^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/M j)) :
    ‖∑ j ∈ J, ∑ h ∈ H j, E j h‖ ≤ 2*C*L*T^((7/8:ℝ)+6*δ) := by
  have hT0 := zero_lt_one.trans_le hT
  have h' := Finset.sum_le_sum (s := J) fun j hj =>
    singleGauss_weil_block hT hδ hδ' (hM j hj).1 (hM j hj).2 hC (H j) (hh j hj) (E j) (hweil j hj)
  simp only [Finset.sum_const,nsmul_eq_mul] at h'
  refine (norm_sum_le ..).trans (h'.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_))
  have he : T^δ*T^((7/8:ℝ)+5*δ) = T^((7/8:ℝ)+6*δ) := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  rw [← he]; ring

private lemma sgMonotoneIBP {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    {F F' : ℝ → ℝ} (hF : ∀ t ∈ uIcc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (uIcc a b)) (hn : ∀ t ∈ uIcc a b, 0 ≤ F' t)
    (hval : ∀ t ∈ uIcc a b, 0 ≤ F t ∧ F t ≤ 1) :
    ‖∫ t in a..b, (F t : ℂ)*Complex.exp (((ω*t : ℝ):ℂ)*Complex.I)‖ ≤ 3/ω := by
  let e (t : ℝ) := Complex.exp (((ω*t : ℝ):ℂ)*Complex.I)
  have he (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
  have ha := hval a left_mem_uIcc
  have hb := hval b right_mem_uIcc
  have hf (t) (ht : t ∈ uIcc a b) : HasDerivAt (fun x => (F x:ℂ)) (F' t:ℂ) t :=
    (Complex.ofRealCLM.hasDerivAt.scomp t (hF t ht)) |>.congr_deriv (by simp)
  have hip := ibp_osc_one hab hω.ne' hf (Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable
  have hnorm (t : ℝ) (ht : t ∈ uIcc a b) : ‖(F t:ℂ)*e t‖ ≤ 1 := by
    rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hval t ht).1]
    exact (hval t ht).2
  have hd : ‖∫ t in a..b, (F' t:ℂ)*e t‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hpt (t) (ht : t ∈ uIcc a b) : ‖(F' t:ℂ)*e t‖ = F' t := by
      rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn t ht)]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
    linarith only [ha.1,hb.2]
  rw [hip]
  refine (norm_sub_le ..).trans ?_
  change ‖((F b : ℂ)*e b - (F a : ℂ)*e a)/((ω:ℂ)*Complex.I)‖ +
    ‖(1/((ω:ℂ)*Complex.I))*(∫ t in a..b, (F' t:ℂ)*e t)‖ ≤ _
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω,
    Complex.norm_I, mul_one, norm_div, norm_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hω, Complex.norm_I, mul_one]
  have H := (norm_sub_le ((F b:ℂ)*e b) ((F a:ℂ)*e a)).trans
    (add_le_add (hnorm b right_mem_uIcc) (hnorm a left_mem_uIcc))
  calc _ ≤ (1+1)/ω+(1/ω)*1 := add_le_add (div_le_div_of_nonneg_right H hω.le)
          (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring

/-- After writing `t = u+s`, one integration in the center `u` gives `3/ω`,
without differentiating the Gaussian in `s`. This is the `M/h` amplitude
for the window version of the shifted-divisor error. -/
theorem singleGauss_window_center_ibp {a b s x ω : ℝ} (hab : a ≤ b)
    (ha : 0 < a+s) (hx : 0 < x) (hω : 0 < ω) :
    ‖∫ u in a..b, V0 1 (u+s) x * Complex.exp (((ω*u : ℝ):ℂ)*Complex.I)‖ ≤ 3/ω := by
  let L (u : ℝ) := 2*Real.log (u+s)-Real.log (4*Real.pi^2*x)
  let F (u : ℝ) := gCDF (L u)
  let D (u : ℝ) := (1/(2*Real.sqrt Real.pi)*Real.exp (-(L u)^2/4))*(2/(u+s))
  have hpos (t) (ht : t ∈ uIcc a b) : 0 < t+s := by
    rw [uIcc_of_le hab] at ht; linarith only [ha,ht.1]
  have hL (t) (ht : t ∈ uIcc a b) : HasDerivAt L (2/(t+s)) t := by
    have h := ((((hasDerivAt_id t).add_const s).log (hpos t ht).ne').const_mul 2).sub_const (Real.log (4*Real.pi^2*x))
    exact h.congr_deriv (by simp [div_eq_mul_inv])
  have hF (t) (ht : t ∈ uIcc a b) : HasDerivAt F (D t) t := (hasDerivAt_gCDF _).comp t (hL t ht)
  have hcL : ContinuousOn L (uIcc a b) := fun t ht => (hL t ht).continuousAt.continuousWithinAt
  have hcD : ContinuousOn D (uIcc a b) := by
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ((hcL.pow 2).neg.div_const 4))).mul
      (continuousOn_const.div (continuous_id.add continuous_const).continuousOn
        (fun t ht => (hpos t ht).ne'))
  have H := sgMonotoneIBP hab hω hF hcD
    (fun t ht => mul_nonneg (by positivity) (div_nonneg zero_le_two (hpos t ht).le))
    (fun t _ => gCDF_bounds (L t))
  have hpt (t) (ht : t ∈ uIcc a b) : V0 1 (t+s) x = (F t:ℂ) := by
    rw [V0_eq_gCDF (hpos t ht) hx, Real.log_div (pow_ne_zero _ (hpos t ht).ne') (by positivity), Real.log_pow]; rfl
  exact (le_of_eq (congrArg norm (intervalIntegral.integral_congr
    (fun t ht => congrArg (· * Complex.exp (((ω*t : ℝ):ℂ)*Complex.I)) (hpt t ht))))).trans H

private lemma sgMass {a b G : ℝ} (hab : a ≤ b) (hG : 0 < G) (u : ℝ) :
    (∫ t in a..b, Real.exp (-((t-u)/G)^2)) ≤ Real.sqrt Real.pi*G := by
  have he (t : ℝ) : -((t-u)/G)^2 = -(1/G^2)*(t-u)^2 := by ring
  simp_rw [he, intervalIntegral.integral_of_le hab]
  have hi := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/G^2)).comp_sub_right u
  refine (MeasureTheory.setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans_eq ?_
  rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(1/G^2)*t^2)) u, integral_gaussian]
  rw [show Real.pi/(1/G^2) = Real.pi*G^2 by simp [div_eq_mul_inv], Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]

private lemma sgReplacementKernel :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x : ℝ}, 0 < t → 0 < x → ‖V4 1 t x - V0 1 t x‖ ≤ C/x := by
  obtain ⟨A,hA,hrep⟩ := norm_V4_sub_V0_le (c := 1) zero_lt_one
  obtain ⟨B,hB,hv⟩ := sgV4compact 0 4
  obtain ⟨D,hD,h0⟩ := norm_V0_le (c := 1) zero_lt_one
  refine ⟨A+B+16*D, by positivity, ?_⟩
  intro t x ht hx
  by_cases h4 : 4 ≤ t
  · refine (hrep h4 hx).trans ?_
    rw [Real.rpow_one, Real.rpow_neg ht.le, Real.rpow_two]
    have he : A*(t^2)⁻¹*(t^2/x) = A/x := by field_simp [ht.ne']
    rw [he]; exact div_le_div_of_nonneg_right (by linarith only [hB,hD]) hx.le
  · have hsmall := (hv x hx).2 t ⟨ht.le,(le_of_not_ge h4)⟩
    have hmodel := h0 ht hx
    rw [Real.rpow_one] at hmodel
    have ht2 : t^2 ≤ 16 := (pow_le_pow_left₀ ht.le (le_of_not_ge h4) 2).trans_eq (by norm_num)
    refine (norm_sub_le ..).trans ((add_le_add hsmall hmodel).trans ?_)
    calc _ ≤ B/x+D*(16/x) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hA]) hx.le

private lemma sgDiffBound {t : ℝ} {C : ℝ} (p : ℕ × ℕ) (hz : ¬ (p.1=0 ∨ p.2=0))
    (hV : 0 < sgX p → ‖V4 1 t (sgX p) - V0 1 t (sgX p)‖ ≤ C/sgX p) :
    ‖offDiagTerm t p.1 p.2 - offDiagTerm0 t p.1 p.2‖ ≤ C*sgWeight p := by
  have hx : 0 < sgX p := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hm : 0 < (p.1:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < ((p.1+p.2 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [offDiagTerm,offDiagTerm0,← mul_sub, norm_mul,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn hm)]
  simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.rpow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_left (hV hx) (by positivity)).trans_eq ?_
  rw [sgWeight,ite_eq_right hz,show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add hx,Real.rpow_one,Real.sqrt_eq_rpow]
  dsimp only [sgX]; ring

/-- Uniform replacement on *any* finite box; this includes the product cutoff
and the surviving range without any cancellation assumption on the summands. -/
theorem singleGauss_finite_replacement :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u : ℝ}, 4 ≤ T → ∀ S : Finset (ℕ × ℕ),
      (∑ p ∈ S, if p.1=0 ∨ p.2=0 then (0:ℝ) else
        ‖∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ) *
          (offDiagTerm t p.1 p.2 - offDiagTerm0 t p.1 p.2)‖) ≤ C*T^(7/8:ℝ) := by
  obtain ⟨K,hK,hbd⟩ := sgReplacementKernel
  let Z := ∑' p, sgWeight p
  have hZ : 0 ≤ Z := tsum_nonneg sgWeight_nonneg
  refine ⟨K*Real.sqrt Real.pi*(Z+1), by positivity, ?_⟩
  intro T u hT S
  have hT0 : 0 < T := by linarith only [hT]
  let G := T^(7/8:ℝ)
  let W (t : ℝ) := Real.exp (-((t-u)/G)^2)
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  have hterm (p : ℕ × ℕ) : (if p.1=0 ∨ p.2=0 then 0 else
      ‖∫ t in (T/8)..(3*T), (W t:ℂ)*(offDiagTerm t p.1 p.2-offDiagTerm0 t p.1 p.2)‖) ≤
      (K*Real.sqrt Real.pi*G)*sgWeight p := by
    by_cases hz : p.1=0 ∨ p.2=0
    · simp [hz,sgWeight]
    rw [ite_eq_right hz]
    have hi : IntervalIntegrable (fun t => W t*(K*sgWeight p)) volume (T/8) (3*T) :=
      (by dsimp [W]; fun_prop : Continuous (fun t => W t*(K*sgWeight p))).intervalIntegrable _ _
    have H := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => (W t:ℂ)*
        (offDiagTerm t p.1 p.2-offDiagTerm0 t p.1 p.2)) hab (Eventually.of_forall fun t ht => by
      change ‖(W t:ℂ)*(offDiagTerm t p.1 p.2-offDiagTerm0 t p.1 p.2)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (sgDiffBound p hz (hbd (by linarith only [ht.1,hT]))) (Real.exp_pos _).le) hi
    refine H.trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (sgMass hab hG u) (mul_nonneg hK.le (sgWeight_nonneg p))).trans_eq (by ring)
  refine (Finset.sum_le_sum (fun p _ => hterm p)).trans ?_
  rw [← Finset.mul_sum]
  have Hz := sgWeight_summable.sum_le_tsum S (fun p _ => sgWeight_nonneg p)
  calc _ ≤ (K*Real.sqrt Real.pi*G)*(Z+1) :=
        mul_le_mul_of_nonneg_left (Hz.trans (by change Z ≤ Z+1; linarith)) (by positivity)
    _ = _ := by dsimp [G]; ring

/-- Integrated absolute product tail for the original `V4` series, including
small heights. No smoothness is required of the bounded weight. -/
theorem singleGauss_integrated_V4_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 4 ≤ T → ∀ {W : ℝ → ℝ},
      (∀ t ∈ Icc (T/8) (3*T), |W t| ≤ 1) →
      (∑' p : ℕ × ℕ, if T^(2+ε/4) < ((p.1*(p.1+p.2) : ℕ):ℝ) then
        ‖∫ t in (T/8)..(3*T), (W t:ℂ)*singleGaussTerm p t‖ else 0) ≤ C*T^(-4:ℝ) := by
  obtain ⟨K,hK,hbd⟩ := sgKernelTail ε hε
  obtain ⟨R,hR,_,hc⟩ := sgCompact 0 48
  let A := K+R*16^5
  have hA : 0 < A := by dsimp [A]; positivity
  let S := ∑' p, sgWeight p
  have hS : 0 ≤ S := tsum_nonneg sgWeight_nonneg
  refine ⟨3*A*(S+1), by positivity, ?_⟩
  intro T hT W hW
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  let f (p : ℕ × ℕ) := if T^(2+ε/4) < sgX p then
      ‖∫ t in (T/8)..(3*T), (W t:ℂ)*singleGaussTerm p t‖ else 0
  have hle (p) : f p ≤ (A*T^(-5:ℝ)*(3*T))*sgWeight p := by
    dsimp [f]; split_ifs with h
    · have hpt (t) (ht : t ∈ Icc (T/8) (3*T)) : ‖singleGaussTerm p t‖ ≤ (A*T^(-5:ℝ))*sgWeight p := by
        by_cases ht2 : 2 ≤ t
        · refine sgExtract (by positivity) (fun hx => ((le_max_left ..).trans (hbd hT1 ht2 ht.2 h)).trans ?_)
          gcongr; exact le_add_of_nonneg_right (by positivity)
        · have hs : T ≤ 16 := by linarith only [ht.1,not_le.mp ht2]
          have hsmall : R ≤ (R*16^5)*T^(-5:ℝ) := by
            rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, Real.rpow_ofNat, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0.le hs 5) hR.le
          refine (hc p t ⟨by linarith only [ht.1,hT],by linarith only [ht.2,hs]⟩).trans
            (mul_le_mul_of_nonneg_right (hsmall.trans ?_) (sgWeight_nonneg p))
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := A*T^(-5:ℝ)*sgWeight p)
        (a := T/8) (b := 3*T) (f := fun t => (W t:ℂ)*singleGaussTerm p t) (by
          intro t ht; rw [uIoc_of_le hab] at ht
          have hI : t ∈ Icc (T/8) (3*T) := ⟨ht.1.le,ht.2⟩
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hW t hI)).trans (hpt t hI))
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
      refine hb.trans ((mul_le_mul_of_nonneg_left (by linarith only [hT] : 3*T-T/8 ≤ 3*T)
          (mul_nonneg (by positivity) (sgWeight_nonneg p))).trans_eq (by ring))
    · exact mul_nonneg (by positivity) (sgWeight_nonneg p)
  have hs := sgWeight_summable.mul_left (A*T^(-5:ℝ)*(3*T))
  have hsum := (hs.of_nonneg_of_le (fun p => by dsimp [f]; split_ifs <;> positivity) hle).tsum_le_tsum hle hs
  change (∑' p, f p) ≤ _
  refine hsum.trans ?_
  rw [tsum_mul_left]; change A*T^(-5:ℝ)*(3*T)*S ≤ _
  have hp : T^(-5:ℝ)*T = T^(-4:ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]; norm_num
  rw [← hp]; nlinarith only [mul_nonneg hA.le (mul_nonneg (Real.rpow_nonneg hT0.le (-5)) hT0.le)]

private lemma sgCenterCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (G : ℝ) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun u : ℝ => ∫ t in a..b, Real.exp (-((t-u)/G)^2) • f t) := by
  have hi {u : ℝ} : IntervalIntegrable (fun t => Real.exp (-((t-u)/G)^2) • f t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((by fun_prop : Continuous (fun t : ℝ => Real.exp (-((t-u)/G)^2))).continuousOn.smul hf).integrableOn_Icc)
  rw [continuous_iff_continuousAt]
  intro u
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact Eventually.of_forall fun _ => hi.def'.aestronglyMeasurable
  · exact Eventually.of_forall fun v => Eventually.of_forall fun t _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf.norm.integrableOn_Icc
  · exact Eventually.of_forall fun t _ => ((by fun_prop : Continuous
      (fun v : ℝ => Real.exp (-((t-v)/G)^2))).smul continuous_const).continuousAt.tendsto

/-- Real finite model of the off-diagonal integral for one center. -/
def singleGaussModel (T ε u : ℝ) : ℝ :=
  4*(∑ p ∈ singleGaussRange T ε, singleGaussModelIntegral T u p).re

private lemma sgModelCont {T : ℝ} (hT : 16 ≤ T) (ε : ℝ) : Continuous (singleGaussModel T ε) := by
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  unfold singleGaussModel
  refine continuous_const.mul (Complex.continuous_re.comp (continuous_finsetSum _ fun p _ => ?_))
  by_cases hz : p.1=0 ∨ p.2=0
  · simp only [singleGaussModelIntegral,hz,↓reduceIte]; exact continuous_const
  · simp only [singleGaussModelIntegral,hz,↓reduceIte]
    have hc := (continuousOn_offDiagTerm0 p.1 p.2).mono (show Icc (T/8) (3*T) ⊆ Ici 2 from
      fun t ht => by change 2 ≤ t; linarith only [ht.1,hT])
    simp only [hz,↓reduceIte] at hc
    exact sgCenterCont hab _ hc

private lemma sgPolynomialGrowth :
    ∃ B : ℝ, 0 < B ∧ ∀ {T t : ℝ}, 32 ≤ T → t ∈ Icc (T/8) (3*T) → |offDiagSum t| ≤ B*T^2 := by
  obtain ⟨C,hC,h⟩ := norm_V4_le (c := 1) (by norm_num) one_ne_zero
  let S := ∑' p, sgWeight p
  have hS : 0 ≤ S := tsum_nonneg sgWeight_nonneg
  refine ⟨36*C*(S+1),by positivity,?_⟩
  intro T t hT ht
  have ht2 : 2 ≤ t := by linarith only [hT,ht.1]
  have hle (p) : ‖singleGaussTerm p t‖ ≤ (C*t^2)*sgWeight p :=
    sgExtract (by positivity) (fun hx => (h ht2 hx).trans_eq (by rw [Real.rpow_one]; ring))
  have hs := sgWeight_summable.mul_left (C*t^2)
  have H := (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm
    (Summable.of_norm_bounded hs hle).norm).trans ((Summable.of_norm_bounded hs hle).norm.tsum_le_tsum hle hs))
  rw [tsum_mul_left] at H
  rw [offDiagSum_eq_tsum_prod ht2, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left H (by norm_num)).trans ?_
  have hsq := pow_le_pow_left₀ (by linarith only [ht2] : 0 ≤ t) ht.2 2
  change 4*(C*t^2*S) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg hC.le hS), mul_nonneg hC.le (sq_nonneg T)]

/-- Comparison for the actual `gaussWin` integral, without any remaining infinite
series. The square-root single-center error contributes only `T^(5/8)` after averaging. -/
theorem singleGauss_window_finite_reduction {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 32 ≤ T →
      let G := T^(7/8:ℝ)
      |(∫ t in (T/4)..(2*T), ((1/(Real.sqrt Real.pi*G)) *
          ∫ u in (T/2)..T, Real.exp (-((t-u)/G)^2)) * offDiagSum t) -
        (1/(Real.sqrt Real.pi*G)) * ∫ u in (T/2)..T, singleGaussModel T ε u| ≤ C*T^(5/8:ℝ) := by
  obtain ⟨B,hB,hgrowth⟩ := sgPolynomialGrowth
  obtain ⟨C,hC,hwin⟩ := singleGauss_window_extended 2 hB.le
  obtain ⟨K,hK,hfin⟩ := singleGauss_finite_reduction hε
  refine ⟨C+K/Real.sqrt Real.pi, by positivity, ?_⟩
  intro T hT G
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  let I (u : ℝ) := ∫ t in (T/8)..(3*T), Real.exp (-((t-u)/G)^2)*offDiagSum t
  have hcont := continuousOn_offDiagSum.mono (show Icc (T/8) (3*T) ⊆ Ici 2 from fun t ht => by
    change 2 ≤ t; linarith only [ht.1,hT])
  have h1 := hwin (by linarith only [hT] : 4 ≤ T) hcont (fun t ht => by simpa only [Real.rpow_two] using hgrowth hT ht)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := T/2) (b := T) (C := K*T^(1/2:ℝ))
    (f := fun u => I u-singleGaussModel T ε u) (by
      intro u hu; rw [uIoc_of_le (by linarith only [hT])] at hu
      exact hfin hT (by linarith only [hu.1,hT]) (by linarith only [hu.2,hT]))
  have hI : Continuous I := sgCenterCont (by linarith only [hT]) G hcont
  rw [intervalIntegral.integral_sub (hI.intervalIntegrable _ _) ((sgModelCont (by linarith only [hT]) ε).intervalIntegrable _ _),
      Real.norm_eq_abs, abs_of_nonneg (by linarith only [hT] : 0 ≤ T-T/2)] at h2
  let k := 1/(Real.sqrt Real.pi*G)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have H := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hT] : T-T/2 ≤ T) (by positivity))) hk
  have he : k*(K*T^(1/2:ℝ)*T) = K/Real.sqrt Real.pi*T^(5/8:ℝ) := by
    have hp : T^(1/2:ℝ)*T/G = T^(5/8:ℝ) := by
      dsimp [G]; conv_lhs => lhs; rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT0,← Real.rpow_sub hT0]; congr 1; norm_num
    rw [← hp]; dsimp [k]; ring
  rw [he, ← abs_of_nonneg hk, ← abs_mul, mul_sub] at H
  let V := ∫ t in (T/4)..(2*T), sgWin T G t*offDiagSum t
  change |V-k*∫ u in (T/2)..T, I u| ≤ _ at h1
  change |V-k*∫ u in (T/2)..T, singleGaussModel T ε u| ≤ _
  have hp := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (-4:ℝ) ≤ 5/8)
  rw [abs_le] at h1 H ⊢
  constructor <;> nlinarith only [h1.1,h1.2,H.1,H.2,mul_le_mul_of_nonneg_left hp hC.le]

/-- The data supplied by a dyadic shifted-divisor asymptotic. The arithmetic
input `weil` is a *per shift* estimate; no aggregate estimate is assumed. -/
structure SingleGaussWeilBlocks (T δ C L : ℝ) where
  dyads : Finset ℤ
  scale : ℤ → ℝ
  shifts : ℤ → Finset ℕ
  error : ℤ → ℕ → ℂ
  count : (dyads.card:ℝ) ≤ L*T^δ
  scale_bounds : ∀ j ∈ dyads, 0 < scale j ∧ scale j ≤ T^(1+δ)
  shift_bounds : ∀ j ∈ dyads, ∀ h ∈ shifts j, 1 ≤ h ∧ (h:ℝ) ≤ scale j/T^(7/8:ℝ)*T^δ
  weil : ∀ j ∈ dyads, ∀ h ∈ shifts j,
    ‖error j h‖ ≤ C*max (T^(7/8:ℝ)) (scale j/(h:ℝ))*(scale j)^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/scale j)

def SingleGaussWeilBlocks.total {T δ C L : ℝ} (b : SingleGaussWeilBlocks T δ C L) : ℂ :=
  ∑ j ∈ b.dyads, ∑ h ∈ b.shifts j, b.error j h

theorem SingleGaussWeilBlocks.bound {T δ C L ε : ℝ} (b : SingleGaussWeilBlocks T δ C L)
    (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L) (hε : 6*δ ≤ ε) :
    |b.total.re| ≤ (2*C*L)*T^(7/8:ℝ)*T^ε := by
  have h := singleGauss_weil_dyads hT hδ hδ' hC b.dyads b.scale b.shifts b.error
    b.count b.scale_bounds b.shift_bounds b.weil
  have hT0 := zero_lt_one.trans_le hT
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  rw [Real.rpow_add hT0, ← mul_assoc (2*C*L)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT hε) (by positivity)

private lemma sgAddBudget {x y U B K : ℝ} (h : |x-y| ≤ B*U) (h' : |y| ≤ K*U) :
    |x| ≤ (B+K)*U := by
  rw [abs_le] at h h' ⊢
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

/-- Single-center closure from the `θ=1/4` estimate blockwise and the separate
main-term estimate. `8δ ≤ ε` absorbs both the cutoff and the dyadic losses. -/
theorem singleGauss_offDiag_of_weil {δ ε C L B : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 8*δ ≤ ε) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (harith : ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      ∃ b : SingleGaussWeilBlocks T δ C L,
        |(∑ p ∈ singleGaussRange T (8*δ), singleGaussModelIntegral T u p).re-b.total.re|
          ≤ B*T^(7/8:ℝ)*T^(8*δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ T u : ℝ, 4 ≤ T → T/4 ≤ u → u ≤ 2*T →
      |∫ t in (T/8)..(3*T), Real.exp (-((t-u)/T^(7/8:ℝ))^2)*offDiagSum t| ≤ K*T^(7/8:ℝ)*T^ε := by
  obtain ⟨K,hK,h⟩ := singleGauss_offDiag_of_finite (ε := 8*δ) (by positivity) (B := B+2*C*L) (by positivity)
    (fun hT hu hu' => by
      obtain ⟨b,hb⟩ := harith hT hu hu'
      have he := b.bound (by linarith only [hT]) hδ.le hδ' hC hL (by linarith only [hδ] : 6*δ ≤ 8*δ)
      rw [mul_assoc] at hb he ⊢
      exact sgAddBudget hb he)
  refine ⟨K,hK,?_⟩
  intro T u hT hu hu'
  exact (h T u hT hu hu').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) hε) (by positivity))

/-- The normalized average of the finite model. -/
def singleGaussWindowModel (T ε : ℝ) :=
  (1/(Real.sqrt Real.pi*T^(7/8:ℝ))) * ∫ u in (T/2)..T, singleGaussModel T ε u

def singleGaussWindowIntegral (T : ℝ) (f : ℝ → ℝ) :=
  ∫ t in (T/4)..(2*T), sgWin T (T^(7/8:ℝ)) t * f t

private lemma sgWin_abs {T G : ℝ} (hT : 0 ≤ T) (hG : 0 < G) (t : ℝ) : |sgWin T G t| ≤ 1 := by
  have hab : T/2 ≤ T := by linarith only [hT]
  have hmass := sgMass hab hG t
  have he (u : ℝ) : ((t-u)/G)^2 = ((u-t)/G)^2 := by ring
  dsimp only [sgWin]
  simp_rw [he]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ => (Real.exp_pos _).le))]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 1/(Real.sqrt Real.pi*G))).trans_eq
    (one_div_mul_cancel (by positivity))

private lemma sgOffDiag_cont_compact (a b : ℝ) : ContinuousOn offDiagSum (Icc a b) := by
  obtain ⟨R,_,hc,h⟩ := sgCompact a b
  have hu := continuousOn_tsum hc (sgWeight_summable.mul_left R) h
  have H : ContinuousOn (fun t => 4*(∑' p, singleGaussTerm p t).re) (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hu)
  refine H.congr ?_
  intro t ht
  change offDiagSum t = 4*(∑' p, singleGaussTerm p t).re
  have hs := Summable.of_norm_bounded (sgWeight_summable.mul_left R) (fun p => h p t ht)
  rw [sgTsumSwap hs,offDiagSum]; congr 2
  exact tsum_congr fun h => by by_cases hh : h=0 <;> simp [singleGaussTerm,hh]

private lemma sgSmallWindow (P : ℝ → ℝ) (hP : ContinuousOn P (Icc 1 64)) :
    ∃ E : ℝ, 0 < E ∧ ∀ {T : ℝ}, 4 ≤ T → T ≤ 32 →
      |singleGaussWindowIntegral T offDiagSum - singleGaussWindowIntegral T P| ≤ E := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((sgOffDiag_cont_compact 1 64).sub hP)
  refine ⟨64*(|M|+1),by positivity,?_⟩
  intro T hT hT'
  let G := T^(7/8:ℝ)
  have hT0 : 0 < T := by linarith only [hT]
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have hab : T/4 ≤ 2*T := by linarith only [hT]
  have hinc : Icc (T/4) (2*T) ⊆ Icc (1:ℝ) 64 := Icc_subset_Icc (by linarith only [hT]) (by linarith only [hT'])
  have hi {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 1 64)) :
      IntervalIntegrable (fun t => sgWin T G t*f t) volume (T/4) (2*T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((sgWin_cont T G).continuousOn.mul (hc.mono hinc)).integrableOn_Icc)
  unfold singleGaussWindowIntegral
  rw [← intervalIntegral.integral_sub (hi (sgOffDiag_cont_compact 1 64)) (hi hP)]
  simp_rw [← mul_sub]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (C := |M|+1)
    (a := T/4) (b := 2*T) (f := fun t => sgWin T G t*(offDiagSum t-P t)) (by
      intro t ht; rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs,abs_mul]
      have h := hM t (hinc ⟨ht.1.le,ht.2⟩)
      exact (mul_le_of_le_one_left (abs_nonneg _) (sgWin_abs hT0.le hG _)).trans
        (h.trans (by linarith only [le_abs_self M])))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (by linarith only [hT,hT'] : 2*T-T/4 ≤ 64)
    (by positivity)).trans_eq (mul_comm ..))

/-- Window closure. The supplied main term can be the quadratic in `log t`
from the shifted-divisor main-term evaluation. The remaining arithmetic errors
are individual `θ=1/4` blocks after one center IBP. -/
theorem singleGauss_window_of_weil {δ ε C L B : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 8*δ ≤ ε) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (P : ℝ → ℝ) (hP : ContinuousOn P (Icc 1 64))
    (harith : ∀ {T : ℝ}, 32 ≤ T → ∃ b : SingleGaussWeilBlocks T δ C L,
      |singleGaussWindowModel T (8*δ) - singleGaussWindowIntegral T P - b.total.re|
        ≤ B*T^((7/8:ℝ)+ε)) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T →
      |singleGaussWindowIntegral T offDiagSum-singleGaussWindowIntegral T P| ≤ K*T^((7/8:ℝ)+ε) := by
  obtain ⟨A,hA,hred⟩ := singleGauss_window_finite_reduction (ε := 8*δ) (by positivity)
  obtain ⟨E,hE,hs⟩ := sgSmallWindow P hP
  refine ⟨A+B+2*C*L+E,by positivity,?_⟩
  intro T hT
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hex : 0 ≤ 7/8+ε := by linarith only [hε,hδ]
  have hp := Real.one_le_rpow hT1 hex
  by_cases h32 : 32 ≤ T
  · obtain ⟨b,hb⟩ := harith h32
    have he := b.bound hT1 hδ.le hδ' hC hL (by linarith only [hε,hδ] : 6*δ ≤ ε)
    rw [mul_assoc, ← Real.rpow_add hT0] at he
    have hmain := sgAddBudget hb he
    have h := (hred h32).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hε,hδ] : (5/8:ℝ) ≤ 7/8+ε)) hA.le)
    change |singleGaussWindowIntegral T offDiagSum-singleGaussWindowModel T (8*δ)| ≤ _ at h
    have hE' := mul_nonneg hE.le (zero_le_one.trans hp)
    rw [abs_le] at hmain h ⊢
    constructor <;> nlinarith only [hmain.1,hmain.2,h.1,h.2,hE']
  · refine (hs hT (le_of_not_ge h32)).trans ?_
    exact (by nlinarith only [hA,hB,mul_nonneg hC hL] : E ≤ A+B+2*C*L+E).trans
      (le_mul_of_one_le_right (by positivity) hp)

/-- On a dyad `m ≍ M`, the gain from one integration in `u` is `M/h`;
the Gaussian in the offset `s` is retained exactly. -/
theorem singleGauss_center_shift_estimate {a b s G x m h : ℝ} (hab : a ≤ b) (ha : 0 < a+s)
    (hx : 0 < x) (hh : 0 < h) (hhm : h ≤ m) :
    ‖∫ u in a..b, (Real.exp (-(s/G)^2):ℂ) * V0 1 (u+s) x *
      (((m+h)/m : ℝ):ℂ)^(((u+s : ℝ):ℂ)*Complex.I)‖ ≤ Real.exp (-(s/G)^2)*(6*m/h) := by
  have hm := hh.trans_le hhm
  let q := h/m
  let ω := Real.log ((m+h)/m)
  let e (v : ℝ) := Complex.exp (((ω*v : ℝ):ℂ)*Complex.I)
  have hq : 0 < q := div_pos hh hm
  have hq1 : q ≤ 1 := (div_le_one hm).mpr hhm
  have hlog : q/2 ≤ ω := by
    change _ ≤ Real.log ((m+h)/m)
    rw [show (m+h)/m = 1+q by dsimp [q]; field_simp]
    refine le_trans ((le_div_iff₀ (by linarith only [hq] : 0 < q+2)).mpr ?_) (Real.le_log_one_add_of_nonneg hq.le)
    nlinarith only [mul_le_mul_of_nonneg_left hq1 hq.le,hq.le]
  have hω := lt_of_lt_of_le (by positivity : 0 < q/2) hlog
  have hid (u : ℝ) : (((m+h)/m : ℝ):ℂ)^(((u+s : ℝ):ℂ)*Complex.I) = e s*e u := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (add_pos hm hh) hm).ne'),
      ← Complex.ofReal_log (div_pos (add_pos hm hh) hm).le]
    dsimp [e,ω]; rw [← Complex.exp_add]; push_cast; congr 1; ring
  have heq : (∫ u in a..b, (Real.exp (-(s/G)^2):ℂ)*V0 1 (u+s) x*
      (((m+h)/m : ℝ):ℂ)^(((u+s : ℝ):ℂ)*Complex.I)) =
      ((Real.exp (-(s/G)^2):ℂ)*e s)*(∫ u in a..b, V0 1 (u+s) x*e u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro u _; dsimp only []; rw [hid]; ring
  rw [heq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    show ‖e s‖=1 by simp [e,Complex.norm_exp],mul_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (singleGauss_window_center_ibp hab ha hx hω).trans ?_
  rw [div_le_div_iff₀ hω hh]
  change h/m/2 ≤ ω at hlog
  have h := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hlog
  have h' := (div_le_iff₀ hm).mp h
  linarith only [h']

/-- Identification of the uniform product-series limit on *every* compact
interval with the original nested definition, including `0 < t < 2`. -/
theorem singleGauss_offDiagSum_eq_product (t : ℝ) :
    offDiagSum t = 4*(∑' p, singleGaussTerm p t).re := by
  obtain ⟨R,_,_,h⟩ := sgCompact t t
  have hs := Summable.of_norm_bounded (sgWeight_summable.mul_left R) (fun p => h p t ⟨le_rfl,le_rfl⟩)
  rw [sgTsumSwap hs, offDiagSum]; congr 2
  exact tsum_congr fun h => by by_cases hh : h=0 <;> simp [singleGaussTerm,hh]

theorem singleGauss_uniform_offDiagSum (a b : ℝ) :
    TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) => fun t =>
      4*(∑ p ∈ s, singleGaussTerm p t).re) offDiagSum atTop (Icc a b) := by
  let L : ℂ →L[ℝ] ℝ := (4:ℝ) • Complex.reCLM
  have h := L.uniformContinuous.comp_tendstoUniformlyOn (singleGauss_uniform_series_compact a b)
  have he : offDiagSum = (fun t => L (∑' p, singleGaussTerm p t)) := funext singleGauss_offDiagSum_eq_product
  rw [he]; exact h

end

end HeathBrown1979
