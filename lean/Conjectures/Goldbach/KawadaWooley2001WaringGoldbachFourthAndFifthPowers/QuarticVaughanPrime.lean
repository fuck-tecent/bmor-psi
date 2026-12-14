import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanRanges

namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

/-- Uniform Type II bound with the coefficient energy of the four Vaughan pieces.
The denominator in the column interval is the actual long-variable dyadic scale. -/
def dyadicBilinearBound (P α E : ℝ) : Prop :=
  ∀ {m u : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ),
    0 < m → m < u → u ≤ 2*m → (m:ℝ) ≤ 2*P^(3/4:ℝ) →
    (m:ℝ) ≤ P → P ≤ 2*(m:ℝ)^2 →
    (∀ n ∈ T, P/(2*m) < (n:ℝ) ∧ (n:ℝ) ≤ 4*(P/(2*m))) →
    (∑ r ∈ Ioc m u, ‖a r‖^2) ≤ (2*m:ℕ)*(1+Real.log (2*P))^3 →
    (∀ n ∈ T, ‖b n‖ ≤ 1+Real.log (2*P)) →
    ‖KawadaWooley.Bilinear.bilinear 4 α m u T lo hi a b‖ ≤ E

private theorem actual_dyadic_estimate {P α E : ℝ} {B X Y U' V' : ℕ}
    (hP : 256 ≤ P) (hB : (B:ℝ) ≤ 2*P) (hV' : V' ≤ B) (h : dyadicBilinearBound P α E)
    (hl : ⌊Real.sqrt P⌋₊ ≤ X)
    (ht : Y ≤ max (⌊P^(1/4:ℝ)⌋₊ * ⌊Real.sqrt P⌋₊) (B/(⌊P^(1/4:ℝ)⌋₊+1)))
    (htB : Y ≤ B) {a b : ℕ → ℝ}
    (ha : a = (fun n : ℕ => Real.log n) ∨ a = (fun _ => 1) ∨
      a = lambdaZero ⌊P^(1/4:ℝ)⌋₊ ⌊Real.sqrt P⌋₊ ∨ a = lambdaOne ⌊Real.sqrt P⌋₊)
    (hb : b = smallMu ⌊Real.sqrt P⌋₊ ∨ b = lambdaZero ⌊P^(1/4:ℝ)⌋₊ ⌊Real.sqrt P⌋₊ ∨
      b = (fun _ => 1) ∨ b = vonMangoldt) :
    dyadicEstimate ⌊P⌋₊ B X Y U' V' α a b E := by
  intro m u hm hmu hut
  obtain ⟨hm',hscale,hmP,hmm⟩ := vaughan_typeII_range hP hB hl hm hmu hut ht
  have hu := hut.trans (min_le_right ..)
  have hub := (hut.trans (min_le_left ..)).trans htB
  obtain ⟨hrow,hcol⟩ := vaughan_coefficients (by linarith : 1 ≤ P) hmu hu
    ((Nat.cast_le.mpr hub).trans hB) hB _ _ ha hb
  apply h _ _ _ _ _ hm' hmu hu hscale hmP hmm (fun _ hn => vaughan_columns hm' hmu hu hB hn) hrow
  intro n hn
  exact hcol n (mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,
    ((mem_Ioc.mp hn).2.trans (min_le_left ..)).trans hV'⟩)

/-- Both non-rational terms of the quartic Type II estimate save at least P^(1/32)
throughout these four ranges. -/
theorem vaughan_scale_saving {P M : ℝ} (hP : 1 ≤ P) (hM : 0 < M)
    (hlo : P ≤ 2*M^2) (hhi : M ≤ 2*P^(3/4:ℝ)) :
    P/Real.sqrt (P/(2*M)) ≤ 2*P^(31/32:ℝ) ∧ P/M^(1/16:ℝ) ≤ 2*P^(31/32:ℝ) := by
  have hp : 0 < P := by linarith
  have hn : 0 < P/(2*M) := by positivity
  have hquarter : P^(1/4:ℝ) ≤ 4*(P/(2*M)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc _ ≤ P^(1/4:ℝ)*(2*(2*P^(3/4:ℝ))) := by gcongr
         _ = _ := by
           rw [show P^(1/4:ℝ)*(2*(2*P^(3/4:ℝ)))=4*(P^(1/4:ℝ)*P^(3/4:ℝ)) by ring,← Real.rpow_add hp]
           norm_num
  have hsr : P^(1/8:ℝ) ≤ 2*Real.sqrt (P/(2*M)) := by
    have h := Real.sqrt_le_sqrt hquarter
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow (P^(1/4:ℝ)),← Real.rpow_mul hp.le,
      show (1/4:ℝ)*(1/2)=1/8 by norm_num,show Real.sqrt 4=2 by norm_num] at h
    exact h
  have hmroot : P^(1/32:ℝ) ≤ 2*M^(1/16:ℝ) := by
    have h := Real.rpow_le_rpow hp.le hlo (by norm_num : (0:ℝ) ≤ 1/32)
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_natCast_mul hM.le,
      show ((2:ℕ):ℝ)*(1/32)=1/16 by norm_num] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have one (d : ℝ) (hd : 0 < d) (h : P^(1/32:ℝ) ≤ 2*d) :
      P/d ≤ 2*P^(31/32:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have hx := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le (31/32:ℝ))
    rw [← Real.rpow_add hp,show (31/32:ℝ)+1/32=1 by norm_num,Real.rpow_one] at hx
    linarith
  exact ⟨one _ (Real.sqrt_pos.mpr hn) ((Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (1/32:ℝ) ≤ 1/8)).trans hsr),
    one _ (by positivity) hmroot⟩

/-- For real endpoints of size P, the number of intervals is absorbed by the
logarithmic prime weight. -/
theorem dyadic_count_div_log {P : ℝ} {B : ℕ} (hP : 256 ≤ P)
    (hFB : ⌊P⌋₊ ≤ B) (hB : (B:ℝ) ≤ 2*P) :
    1 ≤ Real.log ⌊P⌋₊ ∧ ((Nat.log 2 B+1:ℕ):ℝ)/Real.log ⌊P⌋₊ ≤ 6 := by
  let F := ⌊P⌋₊
  have hF : 4 ≤ F := Nat.le_floor (by push_cast; linarith)
  have hf : (4:ℝ) ≤ (F:ℝ) := by exact_mod_cast hF
  have hfpos : 0 < (F:ℝ) := by linarith
  have hBpos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hlog2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have hlarge : 1 ≤ Real.log F := by linarith only [hlog2,hlog4,Real.log_le_log (by norm_num) hf]
  have hfloor : P < (F:ℝ)+1 := Nat.lt_floor_add_one _
  have hb4 : (B:ℝ) ≤ 4*(F:ℝ) := by linarith
  have hlogB := Real.log_le_log hBpos hb4
  rw [Real.log_mul (by norm_num) hfpos.ne'] at hlogB
  have hlogmono := Real.log_le_log (by norm_num) hf
  have hNat := Real.natLog_le_logb B 2
  simp only [Nat.cast_ofNat,Real.logb] at hNat
  have hl := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hNat
  have hN₀ : 0 ≤ (Nat.log 2 B:ℝ) := by positivity
  exact ⟨hlarge,(div_le_iff₀ (by linarith : 0 < Real.log F)).mpr (by
    push_cast
    nlinarith only [hlogB,hNat,hl,hlarge,hlogmono,hlog2,
      mul_nonneg hN₀ (sub_nonneg.mpr (by linarith only [hlog2] : (1/2:ℝ) ≤ Real.log 2))])⟩

set_option maxHeartbeats 900000 in
/-- Fourier sum (3.31) after Vaughan's identity. Only the Type II analytic estimate is
an input; the prime powers, the prime logarithmic weight, and the two small
Vaughan sums all have their actual arithmetic coefficients. -/
theorem prime_quartic_of_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α E : ℝ} {q a : ℕ},
    256 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
    (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 → 0 ≤ E → dyadicBilinearBound P α E →
    let B := ⌊P'⌋₊
    let I := C*(P^(29/32+ε)+(q:ℝ)^ε*QuarticWeight.w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4))
    let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
    ‖∑ n ∈ (Ioc ⌊P⌋₊ B).filter Nat.Prime, KawadaWooley.oscillation 3 α n‖ ≤
      (2*I+4*J+2*Real.sqrt B*Real.log B)/Real.log ⌊P⌋₊ := by
  obtain ⟨C,hC,hsmall⟩ := quartic_small_vaughan hε
  refine ⟨C,hC,?_⟩
  intro P P' α E q a hP hPP' hP' hα hq hcop hqP he hE hII
  let U := ⌊P^(1/4:ℝ)⌋₊
  let V := ⌊Real.sqrt P⌋₊
  let F := ⌊P⌋₊
  let B := ⌊P'⌋₊
  let I := C*(P^(29/32+ε)+(q:ℝ)^ε*QuarticWeight.w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4))
  let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
  change _ ≤ (2*I+4*J+_)/_
  have hF : 2 ≤ F := Nat.le_floor (by push_cast; linarith)
  have hFB : F ≤ B := Nat.floor_mono hPP'
  have hB : (B:ℝ) ≤ 2*P := (Nat.floor_le (by linarith : 0 ≤ P')).trans hP'
  obtain ⟨hU,hUV,hVF,hUVF,hVV,_,_,_⟩ := vaughan_thresholds hP
  have hioc : Ioc 0 U=Icc 1 U := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  have blocks (b : ℕ) (hb : b ∈ Icc F B) :
      ‖block F b (smallMu V) (fun n => Real.log n) 3 α‖ ≤ I+J ∧
      ‖block F b (lambdaZero U V) (fun _ => 1) 3 α‖ ≤ I+2*J ∧
      ‖block F b (fun m => if V < m then lambdaOne V m else 0)
        (fun n => if U < n then vonMangoldt n else 0) 3 α‖ ≤ J := by
    obtain ⟨hFb,hbB⟩ := mem_Icc.mp hb
    have hbb : (b:ℝ) ≤ 2*P := (Nat.cast_le.mpr hbB).trans hB
    have hUVb : U*V ≤ b := hUVF.trans hFb
    have hVb : V ≤ b := hVF.trans hFb
    let t := max P (b:ℝ)
    have ht : t ≤ 2*P := max_le (by linarith) hbb
    have hfloor : ⌊t⌋₊ = b := by
      change ⌊max P (b:ℝ)⌋₊ = b
      rw [(Nat.floor_mono (R := ℝ)).map_max,Nat.floor_natCast,max_eq_right hFb]
    obtain ⟨hI₂,hI₁⟩ := hsmall (V := V) (by linarith : 2 ≤ P) (le_max_left P (b:ℝ)) ht hα hq hcop hqP he
    rw [hfloor] at hI₁ hI₂
    have hI₁' : ‖realRectangle F b 0 U 0 b α (smallMu V) (fun n => Real.log n)‖ ≤ I := by
      unfold realRectangle
      rw [rectangle_full_inner,hioc]
      simpa only [oscillation_eq,Nat.cast_mul,show 3+1=4 by rfl] using hI₁
    have hI₂' : ‖realRectangle F b 0 U 0 b α (lambdaZero U V) (fun _ => 1)‖ ≤ I := by
      unfold realRectangle
      rw [rectangle_full_inner,hioc]
      simpa only [Complex.ofReal_one,one_mul,oscillation_eq,Nat.cast_mul,show 3+1=4 by rfl] using hI₂
    have h₂ := actual_dyadic_estimate (U' := U) (α := α) hP hbb hVb hII hVV (le_max_right ..)
      (Nat.div_le_self b _) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have h₁ := actual_dyadic_estimate (U' := U) (α := α) hP hbb hVb hII hVV (le_max_right ..)
      (Nat.div_le_self b _) (Or.inl rfl) (Or.inl rfl)
    have h₃ := actual_dyadic_estimate (U' := 0) (α := α) hP hbb le_rfl hII le_rfl (le_max_left ..)
      hUVb (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
    have h₄ := actual_dyadic_estimate (U' := U) (α := α) hP hbb le_rfl hII le_rfl (le_max_right ..)
      (Nat.div_le_self b _) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨h₁',h₂',h₃'⟩ := vaughan_dyadic_reduction hFb hU hUV hVF hUVb α hE hI₁' hI₂'
      h₁ h₂ h₃ h₄
    have hJ : ((Nat.log 2 b+1:ℕ):ℝ)*E ≤ J := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast Nat.add_le_add_right (Nat.log_monotone hbB) 1
    exact ⟨h₁'.trans (by gcongr),h₂'.trans (by gcongr),h₃'.trans hJ⟩
  apply (prime_bound_of_blocks U V F B 3 (hU.trans hUV) (hUV.trans hVF) hF hFB α (I+J) (I+2*J) J
    (fun b hb => (blocks b hb).1) (fun b hb => (blocks b hb).2.1) (fun b hb => (blocks b hb).2.2)).trans_eq
  ring

/-- The normalized estimate for the unweighted primes on an arbitrary interval
inside (P,2P]. Dyadic summation costs an absolute constant after restoring the prime weight. -/
theorem prime_quartic_dyadic_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α E : ℝ} {q a : ℕ},
    256 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
    (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 → 0 ≤ E → dyadicBilinearBound P α E →
    ‖∑ n ∈ (Ioc ⌊P⌋₊ ⌊P'⌋₊).filter Nat.Prime, KawadaWooley.oscillation 3 α n‖ ≤
      C*(P^(31/32+ε)+(q:ℝ)^ε*QuarticWeight.w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4))+24*E := by
  obtain ⟨C,hC,h⟩ := prime_quartic_of_dyadic hε
  refine ⟨2*C+8,by linarith,?_⟩
  intro P P' α E q a hP hPP' hP' hα hq hcop hqP he hE hII
  let B := ⌊P'⌋₊
  let F := ⌊P⌋₊
  let X := (q:ℝ)^ε*QuarticWeight.w4 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^4)
  have hx : 0 ≤ X := by dsimp [X]; have := QuarticWeight.w4_nonneg q; positivity
  have hp : 1 ≤ P := by linarith
  have hFB : F ≤ B := Nat.floor_mono hPP'
  have hB : (B:ℝ) ≤ 2*P := (Nat.floor_le (by linarith : 0 ≤ P')).trans hP'
  obtain ⟨hd,hcount⟩ := dyadic_count_div_log hP hFB hB
  have hF : 4 ≤ F := Nat.le_floor (by push_cast; linarith)
  have hf : (4:ℝ) ≤ F := by exact_mod_cast hF
  have hfpos : 0 < (F:ℝ) := by linarith
  have hBpos : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  have hfloor : P < (F:ℝ)+1 := Nat.lt_floor_add_one _
  have hlogB : Real.log B ≤ 2*Real.log F := by
    have hh := Real.log_le_log hBpos (by linarith : (B:ℝ) ≤ 4*F)
    rw [Real.log_mul (by norm_num) hfpos.ne'] at hh
    linarith only [hh,Real.log_le_log (by norm_num) hf]
  have hBroot : Real.sqrt B ≤ 2*P^(31/32+ε) := by
    apply (Real.sqrt_le_sqrt hB).trans
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow P]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hc' := (div_le_iff₀ (by linarith : 0 < Real.log F)).mp hcount
  have hsmall := Real.rpow_le_rpow_of_exponent_le hp (by linarith : 29/32+ε ≤ 31/32+ε)
  have hmain : 2*C*(P^(29/32+ε)+X) ≤ 2*C*(P^(31/32+ε)+X)*Real.log F :=
    (mul_le_mul_of_nonneg_left (add_le_add hsmall (le_refl X)) (by positivity : 0 ≤ 2*C)).trans
      (le_mul_of_one_le_right (by positivity) hd)
  have hpower := mul_le_mul hBroot hlogB (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega)))
    (by positivity)
  have hn := h hP hPP' hP' hα hq hcop hqP he hE hII
  apply hn.trans
  apply (div_le_iff₀ (by linarith : 0 < Real.log F)).mpr
  change 2*(C*(P^(29/32+ε)+X))+4*(((Nat.log 2 B+1:ℕ):ℝ)*E)+2*Real.sqrt B*Real.log B ≤
    ((2*C+8)*(P^(31/32+ε)+X)+24*E)*Real.log F
  nlinarith only [hmain,hpower,mul_le_mul_of_nonneg_right hc' hE,
    mul_nonneg hx (by linarith : 0 ≤ Real.log F)]

end
end KawadaWooley.Vaughan
