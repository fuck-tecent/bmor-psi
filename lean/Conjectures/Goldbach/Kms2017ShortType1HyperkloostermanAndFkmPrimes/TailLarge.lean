import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailVaughan
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.PrimeTransfer

/- For extremely long ranges use Selberg's identity a second time.
It supplies the logarithm needed to pay for the number of dyadic blocks.
For the other lengths the Vaughan estimate suffices. The final bound
retains the full range of eta in the frozen theorem. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

lemma log_step (n : ℕ) (hn : 1 ≤ n) :
    |Real.log ((n+1:ℕ):ℝ) - Real.log (n:ℝ)| * (n:ℝ) ≤ 1 := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : Real.log (n:ℝ) ≤ Real.log ((n+1:ℕ):ℝ) :=
    Real.log_le_log hp (by exact_mod_cast n.le_succ)
  rw [abs_of_nonneg (sub_nonneg.mpr h),← Real.log_div (by positivity) hp.ne']
  apply (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity)) hp.le).trans
  rw [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  push_cast
  linarith

lemma S_basic (Y : ℕ) (f : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    (hf : ∀ n, |f n| ≤ Λ n) (hw : ∀ n, ‖w n‖ ≤ 4) :
    ‖S Y f w‖ ≤ 40 * Y := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, Λ n * 4 := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hf n) (hw n) (norm_nonneg _) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (psi_le _) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

lemma S_smooth {Y : ℕ} (hY : 1 ≤ Y) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 4) :
    ‖S Y (logD Λ) w - (Real.log (Y:ℝ) : ℂ) * S Y Λ w‖ ≤ 40 * Y := by
  have he : S Y (logD Λ) w =
      ∑ n ∈ Ico 1 (Y+1), (Real.log (n:ℝ):ℂ) * ((Λ n:ℂ) * w n) := by
    rw [Ico_add_one_right_eq_Icc]
    refine sum_congr rfl fun n _ => ?_
    rw [logD_apply,Complex.ofReal_mul]
    ring
  rw [he,Fkm2014Kl.abel_sum_identity 1 (Y+1) (fun n => Real.log (n:ℝ))
    (fun n => (Λ n:ℂ)*w n) (by omega),Nat.add_sub_cancel]
  simp only [Ico_add_one_right_eq_Icc,S]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ico 1 Y, (40:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left (S_basic n Λ w
        (fun _ => (abs_of_nonneg vonMangoldt_nonneg).le) hw) (abs_nonneg _)).trans
      linarith only [log_step n (mem_Ico.mp hn).1]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le Y 1) (by norm_num)

section

variable {p Y u : ℕ} [Fact p.Prime] {c : ZMod p}

omit [Fact p.Prime] in
lemma small_log_sum (hu : 1 ≤ u) (hup : u < p) :
    (∑ d ∈ Icc 1 u, |Λ d| / d) ≤ 2 * L p^2 := by
  have hl := L_pos p
  calc
    _ ≤ ∑ d ∈ Icc 1 u, L p * (1 / (d:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      rw [abs_of_nonneg vonMangoldt_nonneg,mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity)
        (show (d:ℝ) ≤ p by exact_mod_cast hd'.trans hup.le)).trans
        (le_add_of_nonneg_left zero_le_one))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (small_inv hu hup.le) hl.le).trans_eq (by ring)

lemma small_conv (hu : 1 ≤ u) (hup : u < p) (huY : u ≤ Y)
    (f : ArithmeticFunction ℝ) (hf : ∀ n, |f n| ≤ Λ n) (c : ZMod p) :
    ‖S Y (headPart u Λ * f) (fun n => G c n)‖ ≤ 80 * Y * L p^2 := by
  rw [cut_sum Y u huY]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 u, 40 * Y * (|Λ d| / d) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hh := S_basic (Y/d) f (fun n => G c (↑(d*n))) hf (fun n => G_bound _ _)
      apply (mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))) (abs_nonneg _)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (small_log_sum hu hup)
        (by positivity : 0 ≤ 40 * (Y:ℝ))).trans_eq (by ring)

lemma selberg_remainder (hu : 1 ≤ u) (hup : u < p) (huY : u ≤ Y)
    (c : ZMod p) :
    ‖S Y (Λ*Λ) (fun n => G c n)‖ ≤ 160 * Y * L p^2 +
      ‖S Y (farΛ u * farΛ u) (fun n => G c n)‖ := by
  have he : Λ*Λ = headPart u Λ * Λ + headPart u Λ * farΛ u + farΛ u * farΛ u := by
    unfold farΛ
    ring
  rw [he,S_add,S_add]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  apply (norm_add_le _ _).trans
  exact (add_le_add (small_conv hu hup huY Λ
    (fun n => (abs_of_nonneg vonMangoldt_nonneg).le) c)
    (small_conv hu hup huY _ (far_bound u) c)).trans_eq (by ring)

lemma selberg_lambda {Y : ℕ} (hY : p^3 ≤ Y) (hc : c ≠ 0)
    (hu : 1 ≤ u) (hup : u < p) (huY : u ≤ Y) :
    ‖S Y Λ (fun n => G c n)‖ * Real.log Y ≤
      520 * Y * L p^3 + ‖S Y (farΛ u * farΛ u) (fun n => G c n)‖ := by
  let w : ℕ → ℂ := fun n => G c n
  have hp := (Fact.out : p.Prime).pos
  have h₁ : ‖S Y twiceΛ w‖ ≤ 320 * Y * L p^3 := by
    apply (selberg (G_center hc) hY).trans
    exact le_of_eq (by field_simp; ring)
  have h₂ := selberg_remainder hu hup huY c
  have h₃ : ‖S Y (logD Λ) w‖ ≤ 320 * Y * L p^3 +
      (160 * Y * L p^2 + ‖S Y (farΛ u * farΛ u) w‖) := by
    have he : logD Λ = twiceΛ - Λ*Λ := by rw [twiceΛ,add_sub_cancel_right]
    rw [he,S_sub]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have h₄ := S_smooth (show 1 ≤ Y by omega) w (fun n => G_bound _ _)
  rw [norm_sub_rev] at h₄
  have h₅ := (norm_le_norm_sub_add ((Real.log (Y:ℝ) : ℂ) * S Y Λ w) (S Y (logD Λ) w)).trans
    (add_le_add h₄ h₃)
  rw [norm_mul,Complex.norm_of_nonneg (log_pos_nat Y),mul_comm] at h₅
  apply h₅.trans
  have h₆ : L p ^ 2 ≤ L p ^ 3 := pow_le_pow_right₀ (L_ge_one p) (by norm_num)
  have h₇ := one_le_pow₀ (L_ge_one p) (n:=3)
  linarith only [mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg Y),
    mul_le_mul_of_nonneg_left h₇ (Nat.cast_nonneg Y)]

end

section
variable {p Y u : ℕ} [Fact p.Prime] {c : ZMod p} {r H : ℝ}

lemma Scales.huge (s : Scales p Y u (r^2)) (hc : c ≠ 0) (h : Envelope p H)
    (hY : p^3 ≤ Y) (hr : 1 ≤ r) (hbig : r ≤ Real.log Y) :
    ‖S Y Λ (fun n => G c n)‖ * r ≤ 672 * H^3 * Y := by
  have hp := (Fact.out : p.Prime).pos
  have hl := L_pos p
  have hly := L_pos Y
  have hlog := large_log hY
  have hlog' : 0 < Real.log Y := zero_lt_one.trans_le hlog
  have hH : 1 ≤ H := by linarith [h.at_least]
  have hLP : L p ≤ H := by linarith [h.high]
  have h₂ := s.conv hc h (g := farΛ u) (h.far _) (far_zero u)
  have h₁ := selberg_lambda hY hc s.lo s.lt (s.lt.le.trans s.base)
  have hY' : L Y ≤ 2 * Real.log Y := by unfold L; linarith
  have hv : ‖S Y (farΛ u * farΛ u) (fun n => G c n)‖ * r ≤
      152 * H^3 * Y * Real.log Y := by
    apply (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by norm_num : (2:ℕ) ≠ 0))
      (norm_nonneg _)).trans
    apply h₂.trans
    calc
      _ ≤ 76 * H * H^2 * Y * (2 * Real.log Y) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hlog'
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hr)).trans
  rw [add_mul]
  have ht : 520 * Y * L p^3 * r ≤ 520 * Y * H^3 * Real.log Y := by gcongr
  exact (add_le_add ht hv).trans_eq (by ring)

lemma Scales.large (s : Scales p Y u (r^2)) (hc : c ≠ 0) (h : Envelope p H)
    (hY : p^3 ≤ Y) (hr : 1 ≤ r) :
    ‖S Y Λ (fun n => G c n)‖ * r ≤ 672 * H^3 * Y := by
  rcases le_total r (Real.log Y) with hh | hh
  · exact s.huge hc h hY hr hh
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hH : 1 ≤ H := by linarith [h.at_least]
  have hL : L Y ≤ 2*r := by unfold L; linarith
  apply le_of_mul_le_mul_right _ hr'
  rw [mul_assoc,← sq]
  apply (s.moderate hc h).trans
  have hs := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 200 * H^3 * Y)
  linarith only [hs,show 0 ≤ H^3 * Y * r by positivity]

lemma Scales.small (s : Scales p Y u r) (hc : c ≠ 0) (h : Envelope p H) (hY : Y ≤ p^3) :
    ‖S Y Λ (fun n => G c n)‖ * r ≤ 600 * H^4 * Y := by
  have hp := (Fact.out : p.Prime).pos
  have hy := hp.trans_le s.base
  have hH : 1 ≤ H := by linarith [h.at_least]
  have hL : L Y ≤ 3*H := by
    have hl := Real.log_le_log (by positivity : (0:ℝ)<Y)
      (show (Y:ℝ) ≤ (p:ℝ)^3 by exact_mod_cast hY)
    rw [Real.log_pow] at hl
    norm_num at hl
    have hh := h.high
    unfold L at hh ⊢
    linarith [log_pos_nat p]
  exact (s.moderate hc h).trans ((mul_le_mul_of_nonneg_left hL
    (by positivity : 0 ≤ 200 * H^3 * Y)).trans_eq (by ring))

end

section
variable {p Y : ℕ} [Fact p.Prime]

lemma select_scales (hY : (p:ℝ) ^ (17/16 : ℝ) ≤ Y) :
    ∃ u : ℕ, Scales p Y u ((p:ℝ) ^ (1/32 : ℝ)) ∧
      (p^3 ≤ Y → Scales p Y u (((p:ℝ) ^ (1/32 : ℝ))^2)) := by
  let r := (p:ℝ) ^ (1/32 : ℝ)
  let x := (p:ℝ) ^ (1/4 : ℝ)
  let u := ⌊x⌋₊
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans hp'
  have hr : 1 ≤ r := Real.one_le_rpow hp'.le (by norm_num)
  have hx : 1 ≤ x := Real.one_le_rpow hp'.le (by norm_num)
  have hu : 1 ≤ u := Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ x)
  have hup : u < p := by
    apply (Nat.floor_lt (zero_le_one.trans hx)).mpr
    exact Real.rpow_lt_self_of_one_lt hp' (by norm_num)
  have hu' : (u:ℝ)^2 ≤ Real.sqrt p := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg u) (Nat.floor_le (zero_le_one.trans hx)) 2).trans
    unfold x
    rw [← Real.rpow_mul_natCast hp0.le,Real.sqrt_eq_rpow]
    norm_num
  have hgg : (r^2)^2 ≤ (u:ℝ)+1 := by
    apply le_trans _ (Nat.lt_floor_add_one x).le
    unfold r x
    rw [← Real.rpow_mul_natCast hp0.le,← Real.rpow_mul_natCast hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp'.le (by norm_num)
  have hrr : r^2 ≤ (r^2)^2 := le_self_pow₀ (one_le_pow₀ hr) (by norm_num)
  refine ⟨u,⟨hu,hup,hu',hr,hrr.trans hgg,?_⟩,fun hy =>
    ⟨hu,hup,hu',one_le_pow₀ hr,hgg,?_⟩⟩
  · apply le_trans _ hY
    rw [← Real.rpow_mul_natCast hp0.le, show (17/16:ℝ) = 1 + 1/32 * ↑(2:ℕ) by norm_num,
      Real.rpow_add hp0, Real.rpow_one]
  · apply le_trans _ (show (p:ℝ)^3 ≤ Y by exact_mod_cast hy)
    rw [← Real.rpow_mul_natCast hp0.le,← Real.rpow_mul_natCast hp0.le]
    calc
      _ = (p:ℝ)^(1 + 1/32*(↑(2:ℕ):ℝ)*↑(2:ℕ) : ℝ) := by
        rw [Real.rpow_add hp0, Real.rpow_one]
      _ ≤ (p:ℝ) ^ (↑(3:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hp'.le (by norm_num)
      _ = _ := Real.rpow_natCast _ _

lemma G_long {H : ℝ} (h : Envelope p H) {c : ZMod p} (hc : c ≠ 0)
    (hY : (p:ℝ) ^ (17/16 : ℝ) ≤ Y) :
    ‖S Y Λ (fun n => G c n)‖ * (p:ℝ) ^ (1/32 : ℝ) ≤ 672 * H^4 * Y := by
  obtain ⟨u,s,t⟩ := select_scales hY
  rcases le_total Y (p^3) with hy|hy
  · exact (s.small hc h hy).trans (by gcongr; norm_num)
  · have hH : 1 ≤ H := by linarith [h.at_least]
    apply ((t hy).large hc h hy s.one).trans
    gcongr
    norm_num

lemma unmodified {H : ℝ} (h : Envelope p H) {c : ZMod p} (hc : c ≠ 0)
    (hY : (p:ℝ) ^ (17/16 : ℝ) ≤ Y) :
    ‖S Y Λ (fun n => Fkm2014Kl.normKl p (c*n))‖ * (p:ℝ) ^ (1/32 : ℝ) ≤ 682 * H^4 * Y := by
  have hH : 1 ≤ H := by linarith [h.at_least]
  obtain ⟨u,s,_⟩ := select_scales hY
  have hp := (Fact.out : p.Prime).pos
  have hr : (Real.sqrt (p:ℝ))⁻¹ * (p:ℝ) ^ (1/32 : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt (p:ℝ)),mul_one]
    exact Real.le_sqrt_of_sq_le s.rp
  apply (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ (S Y Λ (fun n => G c n)))
    (by positivity : 0 ≤ (p:ℝ)^(1/32 : ℝ))).trans
  rw [norm_sub_rev,add_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right (S_change Y Λ c) (by positivity))
    (G_long h hc hY)).trans
  rw [mul_assoc (∑ _n ∈ _, _)]
  have hh := (mul_le_of_le_one_right (show 0 ≤ ∑ n ∈ Icc 1 Y, |Λ n| by positivity) hr).trans
    (head_Λ_mass Y)
  linarith only [hh, mul_le_mul_of_nonneg_right (one_le_pow₀ hH (n:=4)) (Nat.cast_nonneg Y)]

end

lemma finish_exponents {p X K V η : ℝ} (hp : 1 ≤ p) (hx : 0 < X) (hk : 1 ≤ K)
    (he : η < 1/48) (h : V * p ^ (1/32:ℝ) ≤ 682 * (K*p^(1/1000:ℝ))^4 * X) :
    V ≤ 682 * K^4 * primeScale p η X := by
  have hp0 := zero_lt_one.trans_le hp
  have hs : 1 ≤ (1+p/X)^(1/12:ℝ) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < p^(1/32:ℝ))
  apply h.trans
  rw [mul_pow, ← Real.rpow_mul_natCast hp0.le]
  have hm : p ^ ((1:ℝ)/1000 * ↑(4:ℕ)) ≤ p ^ (-η+1/32) :=
    Real.rpow_le_rpow_of_exponent_le hp (by push_cast; linarith)
  have ht := mul_le_mul hs hm (by positivity) (by positivity)
  rw [one_mul,Real.rpow_add hp0] at ht
  unfold primeScale
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 682 * K^4 * X)]

theorem mang_large {η : ℝ} (he : η < 1/48) :
    mangRange (fun p Y => (p:ℝ)^(17/16:ℝ) ≤ Y) η := by
  obtain ⟨K,hK,hE⟩ := envelope_exists
  refine ⟨682*K^4,by positivity,?_⟩
  intro p _ hp Y hY hy a ha
  exact finish_exponents (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (by positivity) hK he (unmodified (hE p Fact.out) (coprime_unit ha) hy)

end KmsFkm.Elementary
