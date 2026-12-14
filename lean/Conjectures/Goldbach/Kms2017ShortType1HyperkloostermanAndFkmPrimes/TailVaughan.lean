import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailCutoff

/- Complete periods for the centered kernel and summation by parts give
the two Type I estimates. Combine them with the hyperbolic Type II sum.
The strength parameter r measures the saving before logarithmic losses. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

open Fkm2014Kl

section
variable {p : ℕ} [Fact p.Prime] {c : ZMod p}

lemma G_sum (hc : c ≠ 0) {d : ZMod p} (hd : d ≠ 0) (T : ℕ) :
    ‖∑ n ∈ Icc 1 T, G c (d*n)‖ ≤ 7 * Real.sqrt p * L p := by
  have hh := each_period (fun n => G c (d*n)) (T/p) (Nat.mod T p)
  rw [show p*(T/p) + Nat.mod T p = T from Nat.div_add_mod T p,((G_center hc).scaled d).mean,smul_zero,zero_add] at hh
  rw [hh]
  have he (z : ZMod p) : ‖G c (d*z) - normKl p ((c*d)*z)‖ ≤ (Real.sqrt (p:ℝ))⁻¹ := by
    rw [mul_assoc]
    exact G_move _ _
  have hp := (Fact.out : p.Prime).pos
  have h1 := Medium.long_interval (mul_ne_zero hc hd) 1 (Nat.mod T p+1)
  rw [Ico_add_one_right_eq_Icc] at h1
  apply (norm_le_norm_sub_add _ (∑ n ∈ Icc 1 (Nat.mod T p), normKl p (c*d*(n:ZMod p)))).trans
  rw [← sum_sub_distrib]
  have h2 : (∑ _n ∈ Icc 1 (Nat.mod T p), (Real.sqrt (p:ℝ))⁻¹) ≤ Real.sqrt (p:ℝ) := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),Real.mul_self_sqrt (by positivity)]
    exact_mod_cast (Nat.mod_lt T hp).le
  apply (add_le_add ((norm_sum_le _ _).trans
    ((sum_le_sum (fun (n : ℕ) _ => he n)).trans h2)) h1).trans
  unfold L
  linarith only [mul_nonneg (Real.sqrt_nonneg (p:ℝ)) (log_pos_nat p)]

lemma G_log_sum (hc : c ≠ 0) {d : ZMod p} (hd : d ≠ 0) {Y T : ℕ} (hT : T ≤ Y) :
    ‖∑ n ∈ Icc 1 T, (Real.log (n:ℝ) : ℂ) * G c (d*n)‖ ≤
    14 * Real.sqrt p * L p * L Y := by
  have hL := L_pos p
  have hL' := L_pos Y
  by_cases ht : T = 0
  · rw [ht,Icc_eq_empty (by omega),sum_empty,norm_zero]
    positivity
  have hm (t : ℕ) (ht : 1 ≤ t) : Real.log (t:ℝ) ≤ Real.log ((t+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast t.le_succ)
  apply (abel_monotone (fun n => Real.log (n:ℝ)) (fun n => G c (d*n)) _
    T (fun t _ => log_pos_nat t) hm (G_sum hc hd) (by omega)).trans
  have hl : Real.log (T:ℝ) ≤ L Y := (Real.log_le_log (by positivity)
    (show (T:ℝ) ≤ Y by exact_mod_cast hT)).trans (le_add_of_nonneg_left zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 14 * Real.sqrt p * L p)]

end

lemma cut_sum (Y u : ℕ) (hu : u ≤ Y) (f h : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    S Y (headPart u f * h) g =
      ∑ d ∈ Icc 1 u, (f d:ℂ) * S (Y/d) h (fun n => g (d*n)) := by
  rw [S_mul]
  have he : (Icc 1 Y).filter (fun d => d ≤ u) = Icc 1 u := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  rw [← he,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [cut_value]
  split <;> simp [S]

lemma head_mass (Y u : ℕ) (f : ArithmeticFunction ℝ) (w : ℕ → ℂ) {A : ℝ} (ha : 0 ≤ A)
    (hw : ∀ n, ‖w n‖ ≤ A) :
    ‖S Y (headPart u f) w‖ ≤ (∑ n ∈ Icc 1 u, |f n|) * A := by
  rw [S]
  apply (norm_sum_le _ _).trans
  have he : (Icc 1 Y).filter (fun d => d ≤ u) ⊆ Icc 1 u := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (f:=fun n => |f n|)
    he (fun _ _ _ => abs_nonneg _)) ha)
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,cut_value]
  split
  · exact mul_le_mul_of_nonneg_left (hw n) (abs_nonneg _)
  · simp

lemma S_zeta (Y : ℕ) (g : ℕ → ℂ) :
    S Y (ζ : ArithmeticFunction ℝ) g = ∑ n ∈ Icc 1 Y, g n := by
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  simp [hn']

lemma S_add (Y : ℕ) (a b : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    S Y (a+b) g = S Y a g + S Y b g := by
  simp only [S,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

lemma S_sub (Y : ℕ) (a b : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    S Y (a-b) g = S Y a g - S Y b g := by
  simp only [S,sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma head_Λ_mass (u : ℕ) :
    ∑ d ∈ Icc 1 u, |Λ d| ≤ 10 * u := by
  simp only [abs_of_nonneg (vonMangoldt_nonneg (n:=_))]
  exact psi_le u

lemma cut_convolution (Y u : ℕ) (hu : u ≤ Y) (a b : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    {B : ℝ} (hs : ∀ d ∈ Icc 1 u, ‖S (Y/d) b (fun n => w (d*n))‖ ≤ B) :
    ‖S Y (headPart u a*b) w‖ ≤ (∑ d ∈ Icc 1 u, |a d|) * B := by
  rw [cut_sum Y u hu,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d hd => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hs d hd) (abs_nonneg _)

lemma head_μ_mass (u : ℕ) : (∑ d ∈ Icc 1 u, |(μ : ArithmeticFunction ℝ) d|) ≤ u := by
  apply (sum_le_card_nsmul _ _ (1:ℝ) (by
    intro d _
    rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n:=d)))).trans
  simp [Nat.card_Icc]

section
variable {p Y u : ℕ} [Fact p.Prime] {c : ZMod p}

lemma type_I_log (hc : c ≠ 0) (hup : u < p) (huY : u ≤ Y) :
    ‖S Y (headPart u μ * ArithmeticFunction.log) (fun n => G c n)‖ ≤
      u * (14 * Real.sqrt p * L p * L Y) := by
  have hL := L_pos p
  have hL' := L_pos Y
  apply le_trans _ (mul_le_mul_of_nonneg_right (head_μ_mass u) (by positivity))
  apply cut_convolution _ _ huY
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  simp only [S,ArithmeticFunction.log_apply,Nat.cast_mul]
  exact G_log_sum hc (nat_unit hd (hd'.trans_lt hup)) (Nat.div_le_self _ _)

lemma type_I_two (hc : c ≠ 0) (hup : u < p) (huY : u^2 ≤ Y) :
    ‖S Y (headPart u μ * headPart u Λ * (ζ : ArithmeticFunction ℝ)) (fun n => G c n)‖ ≤
      u * (10 * u * (7 * Real.sqrt p * L p)) := by
  have hL := L_pos p
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (head_μ_mass u) (by positivity))
  apply cut_convolution _ _ ((Nat.le_self_pow (by norm_num) _).trans huY)
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  apply le_trans _ (mul_le_mul_of_nonneg_right (head_Λ_mass u) (by positivity))
  have hu : u ≤ Y/d := (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left u hd').trans (by rwa [← sq]))
  apply cut_convolution _ _ hu
  intro e he
  obtain ⟨he,he'⟩ := mem_Icc.mp he
  simp only [S_zeta,Nat.cast_mul,← mul_assoc]
  exact G_sum hc (mul_ne_zero (nat_unit hd (hd'.trans_lt hup)) (nat_unit he (he'.trans_lt hup))) _

lemma type_I_head (c : ZMod p) (Y u : ℕ) : ‖S Y (headPart u Λ) (fun n => G c n)‖ ≤ 40 * u := by
  exact (head_mass Y u Λ (fun n => G c n) (by norm_num : (0:ℝ)≤4) (fun n => G_bound _ _)).trans
    ((mul_le_mul_of_nonneg_right (head_Λ_mass u) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))

end

section

variable {p Y u : ℕ} [Fact p.Prime] {c : ZMod p}

noncomputable def smallPart (u : ℕ) : ArithmeticFunction ℝ :=
  headPart u μ * ArithmeticFunction.log + headPart u Λ -
    headPart u μ * headPart u Λ * (ζ : ArithmeticFunction ℝ)

lemma type_I (hc : c ≠ 0) (hu : 1 ≤ u) (hup : u < p) (hY : p ≤ Y)
    (hu' : (u:ℝ)^2 ≤ Real.sqrt p) :
    ‖S Y (smallPart u) (fun n => G c n)‖ ≤ 124 * p * L p * L Y := by
  have hp := (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hL := L_pos p
  have hL' := L_pos Y
  have hs : Real.sqrt (p:ℝ) ≤ p := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have huY : u^2 ≤ Y := le_trans (show u^2 ≤ p by exact_mod_cast hu'.trans hs) hY
  have hroot : (u:ℝ)^2 * Real.sqrt p ≤ p :=
    (mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
  have hh₁ : u * (14 * Real.sqrt p * L p * L Y) ≤ 14 * p * L p * L Y := by
    have hu₂ : (u:ℝ) * Real.sqrt p ≤ p :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (u:ℝ) ≤ (u:ℝ)^2)
        (Real.sqrt_nonneg _)).trans hroot
    linarith only [mul_le_mul_of_nonneg_right hu₂ (by positivity : 0 ≤ 14 * L p * L Y)]
  have hh₂ : u * (10 * u * (7 * Real.sqrt p * L p)) ≤ 70 * p * L p * L Y := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (L_ge_one Y))
    linarith only [mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ 70 * L p)]
  have hh₃ : (40:ℝ)*u ≤ 40 * p * L p * L Y := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (L_ge_one Y))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (L_ge_one p))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hup.le) (by norm_num)
  rw [smallPart,S_sub,S_add]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((type_I_log hc hup (hup.le.trans hY)).trans hh₁)
      ((type_I_head c Y u).trans hh₃)))
    ((type_I_two hc hup huY).trans hh₂)).trans
  exact le_of_eq (by ring)

noncomputable def farΛ (u : ℕ) := Λ - headPart u Λ

lemma far_zero (u : ℕ) : ∀ m, m ≤ u → farΛ u m = 0 := by
  intro m hm
  rw [farΛ,sub_apply,cut_value,ite_eq_left hm,sub_self]

lemma far_bound (u n : ℕ) : |farΛ u n| ≤ Λ n := by
  rw [farΛ,sub_apply,cut_value]
  split
  · simp
  · rw [sub_zero,abs_of_nonneg vonMangoldt_nonneg]

end

structure Scales (p Y u : ℕ) (r : ℝ) : Prop where
  lo : 1 ≤ u
  lt : u < p
  top : (u:ℝ)^2 ≤ Real.sqrt p
  one : 1 ≤ r
  cap : r^2 ≤ (u:ℝ) + 1
  length : p * r^2 ≤ Y

namespace Scales
variable {p Y u : ℕ} [Fact p.Prime] {c : ZMod p} {H r : ℝ} (s : Scales p Y u r)

omit [Fact p.Prime] in
lemma rp (s : Scales p Y u r) : r^2 ≤ p :=
  s.cap.trans (by exact_mod_cast (Nat.succ_le_of_lt s.lt))

omit [Fact p.Prime] in
lemma short (s : Scales p Y u r) : (p:ℝ) * r ≤ Y :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ s.one (by norm_num : (2:ℕ) ≠ 0))
    (Nat.cast_nonneg p)).trans s.length

omit [Fact p.Prime] in
lemma base (s : Scales p Y u r) : p ≤ Y := by
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg p) s.one).trans s.short

lemma conv (s : Scales p Y u r) (hc : c ≠ 0) (h : Envelope p H)
    {g : ArithmeticFunction ℝ} (hg : Regular p H g) (h0 : ∀ n, n ≤ u → g n = 0) :
    ‖S Y (farΛ u * g) (fun n => G c n)‖ * r ≤ 76 * L p * H^2 * Y * L Y :=
  type_II hc (by linarith [h.at_least]) (h.far u) hg (far_zero u) h0
    (zero_lt_one.trans_le s.one) s.rp s.cap s.length ((Fact.out : p.Prime).one_le.trans s.base)

lemma moderate (s : Scales p Y u r) (hc : c ≠ 0) (h : Envelope p H) :
    ‖S Y Λ (fun n => G c n)‖ * r ≤ 200 * H^3 * Y * L Y := by
  have hL := L_pos p
  have hL' := L_pos Y
  have hH : 1 ≤ H := by linarith [h.at_least]
  have hLP : L p ≤ H := by linarith [h.high]
  have he : Λ = smallPart u + farΛ u * remPart u := vaughan u
  have h₁ := s.conv hc h (h.rem s.lo s.lt) (fun _ hn => rem_zero hn)
  have h₂ := type_I hc s.lo s.lt s.base s.top
  rw [he,S_add]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (zero_lt_one.trans_le s.one).le).trans
  rw [add_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right h₂ (zero_lt_one.trans_le s.one).le) h₁).trans
  have hs := mul_le_mul_of_nonneg_right s.short (by positivity : 0 ≤ 124 * L p * L Y)
  have hm := mul_le_mul_of_nonneg_right (hLP.trans (le_self_pow₀ hH (by norm_num : (3:ℕ) ≠ 0)))
    (by positivity : 0 ≤ 124 * Y * L Y)
  have hn := mul_le_mul_of_nonneg_right hLP (by positivity : 0 ≤ 76 * H^2 * Y * L Y)
  linarith only [hs,hm,hn]

end Scales

end KmsFkm.Elementary
