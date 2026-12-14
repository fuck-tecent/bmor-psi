import Conjectures.Tfc.Tf030.Prefixes

namespace Tf030Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem pushed_bound (hA : Integrable A (seg 1)) (hB : Integrable B (seg 1))
    (hP : Integrable P (seg 1))
    (hB₀ : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ B s)
    (hP₀ : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ P s)
    (hin : ∀ s ∈ Ioo (0:ℝ) 1, 2*s < 1 → A s ≤ B (2*s))
    (hout : ∀ s ∈ Ioo (0:ℝ) 1, 1 ≤ 2*s → A s ≤ P s) :
    (∫ s, A s ∂seg 1) ≤ (∫ s, P s ∂seg 1) + (∫ s, B s ∂seg 1)/2 := by
  let Q := (Ioo (0:ℝ) 1).indicator B
  have hQ : Integrable Q volume := (integrable_indicator_iff measurableSet_Ioo).mpr hB
  have hQ₀ : ∀ s, 0 ≤ Q s := indicator_nonneg hB₀
  have hi : Integrable (fun s : ℝ => Q (2*s)) volume :=
    (integrable_comp_smul_iff volume Q (by norm_num : (2:ℝ)≠0)).mpr hQ
  have hj : Integrable (fun s : ℝ => Q (2*s)) (seg 1) := hi.integrableOn
  have hw : (∫ s : ℝ, Q (2*s) ∂seg 1) ≤ (∫ s, B s ∂seg 1)/2 := by
    apply le_trans (setIntegral_le_integral (s:=Ioo (0:ℝ) 1) hi
      (Eventually.of_forall (fun s => hQ₀ (2*s))))
    rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    unfold Q seg
    rw [integral_indicator measurableSet_Ioo]
    linarith
  calc
    _ ≤ ∫ s, P s + Q (2*s) ∂seg 1 := by
      apply integral_mono_ae hA (hP.add hj)
      filter_upwards [on_seg] with s hs
      rcases lt_or_ge (2*s) 1 with h|h
      · apply le_trans _ (le_add_of_nonneg_left (hP₀ s hs))
        change A s ≤ Q (2*s)
        rw [show Q (2*s)=B (2*s) from indicator_of_mem
          (show 2*s ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hs.1],h⟩) B]
        exact hin s hs h
      exact (hout s hs h).trans (le_add_of_nonneg_right (hQ₀ _))
    _ ≤ _ := by rw [integral_add hP hj];exact add_le_add le_rfl hw

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def skew (a b : ℝ) := (a-b)/(a+b)

theorem skew_sq (ha : 0 < a) (hb : 0 < b) : (skew a b)^2 ≤ 1 := by
  rw [skew,div_pow,div_le_iff₀ (by positivity)]
  nlinarith [mul_pos ha hb]

theorem root_power (ha : 0 < a) (β : ℝ) :
    (Real.sqrt a)^(2*β) = a^β := by
  rw [Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt ha.le]

theorem mean_root (hβ : 0 < β) (hβ' : 2*β ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    powMean β a b ≤ ((Real.sqrt a + Real.sqrt b)/2)^2 := by
  apply (Real.rpow_le_rpow_iff (mean_pos β ha hb).le (sq_nonneg _) hβ).mp
  rw [mean_eq hβ ha.le hb.le,← Real.rpow_two,← Real.rpow_mul (by positivity)]
  have hm := (Real.concaveOn_rpow (by positivity : 0 ≤ 2*β) hβ').2
    (mem_Ici.mpr (Real.sqrt_nonneg a)) (mem_Ici.mpr (Real.sqrt_nonneg b))
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  simp only [smul_eq_mul,root_power ha,root_power hb] at hm
  rw [show (√a+√b)/2=1/2*√a+1/2*√b by ring]
  linarith only [hm]

theorem mean_skew (hβ : 0 < β) (hβ' : 2*β ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    powMean β a b ≤ (a+b)/2 * (1-(skew a b)^2/4) := by
  apply (mean_root hβ hβ' ha hb).trans
  rw [show ((√a+√b)/2)^2 = (a+b+2*(√a*√b))/4 by
    linarith only [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]]
  have hsq : (√a*√b)^2 = a*b := by rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  unfold skew
  field_simp
  linarith only [hsq,sq_nonneg (a+b-2*(√a*√b))]

theorem high_gap (h : Window L U β d n k) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : c ≤ powMean β a b) :
    c^n + (powMean β a b)^n * (skew a b)^2 / 4 ≤ (a^n+b^n)/2 := by
  let m := (a+b)/2
  let v := powMean β a b
  have hn := h.n1
  have hv := mean_pos β ha hb
  have hm : 0 < m := by unfold m; positivity
  have hvm : v ≤ m := mean_le h.bp (by linarith [h.bu]) ha hb
  have hw : v^n ≤ m^n*(1-(skew a b)^2/4) := by
    have hz := Real.rpow_le_rpow_of_exponent_ge (div_pos hv hm)
      ((div_le_one hm).mpr hvm) hn.le
    rw [Real.div_rpow hv.le hm.le,Real.rpow_one] at hz
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact hz.trans ((div_le_iff₀ hm).mpr (by
      rw [mul_comm]
      exact mean_skew h.bp (by linarith [h.bu]) ha hb))
  have hj : m^n ≤ (a^n+b^n)/2 := by
    have hz := (convexOn_rpow hn.le).2 (mem_Ici.mpr ha.le) (mem_Ici.mpr hb.le)
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
    simp only [smul_eq_mul] at hz
    rw [show m=1/2*a+1/2*b by unfold m;ring]
    linarith only [hz]
  have hvn := Real.rpow_le_rpow hv.le hvm (zero_le_one.trans hn.le)
  have hcn := Real.rpow_le_rpow hc hc' (zero_le_one.trans hn.le)
  apply le_trans _ hj
  linarith only [hw,hcn,mul_le_mul_of_nonneg_right hvn (sq_nonneg (skew a b))]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def mix (β a b : ℝ) := a^β/(a^β+b^β)
def plane (β a b x y : ℝ) := mix β a b*(x/a)+mix β b a*(y/b)

theorem mix_pos (β : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < mix β a b := by
  unfold mix;positivity

theorem mix_add (β : ℝ) (ha : 0 < a) (hb : 0 < b) : mix β a b + mix β b a = 1 := by
  unfold mix
  rw [add_comm (b^β),← add_div,div_self (by positivity)]

theorem mix_lb (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C)
    (ha : 0 < a) (hb : 0 < b) (hh : b ≤ C^2*a) :
    1/(2*C^2) ≤ mix β a b := by
  have hc := zero_lt_one.trans_le hC
  have hz : b^β ≤ C^2*a^β := by
    apply (Real.rpow_le_rpow hb.le hh hβ.le).trans
    rw [Real.mul_rpow (by positivity) ha.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hC) hβ') (by positivity)
  unfold mix
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hz,le_mul_of_one_le_left (Real.rpow_nonneg ha.le β) (one_le_pow₀ (n:=2) hC)]

theorem mix_mean (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (powMean β x y / powMean β a b)^β =
      mix β a b*(x/a)^β + mix β b a*(y/b)^β := by
  rw [Real.div_rpow (mean_pos β hx hy).le (mean_pos β ha hb).le,
    mean_eq hβ hx.le hy.le,mean_eq hβ ha.le hb.le,
    Real.div_rpow hx.le ha.le, Real.div_rpow hy.le hb.le]
  unfold mix;rw [add_comm (b^β)]
  field_simp

theorem mix_tangent (hβ : 0 < β) (hβ' : 2*β ≤ 1) (ha : 0 < a) (hb : 0 < b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mix β a b * mix β b a * (√(x/a)-√(y/b))^2 ≤
      plane β a b x y - powMean β x y / powMean β a b := by
  let m := mix β a b
  let w := mix β b a
  have hm : 0 < m := mix_pos β ha hb
  have hw : 0 < w := mix_pos β hb ha
  have hmw : m+w=1 := mix_add β ha hb
  have hx' := div_pos hx ha
  have hy' := div_pos hy hb
  have hz : powMean β x y / powMean β a b ≤ (m*√(x/a)+w*√(y/b))^2 := by
    apply (Real.rpow_le_rpow_iff (div_pos (mean_pos β hx hy) (mean_pos β ha hb)).le
      (sq_nonneg _) hβ).mp
    rw [mix_mean hβ ha hb hx hy,← Real.rpow_two,← Real.rpow_mul (by positivity)]
    have he := (Real.concaveOn_rpow (by positivity : 0 ≤ 2*β) hβ').2
      (mem_Ici.mpr (Real.sqrt_nonneg (x/a))) (mem_Ici.mpr (Real.sqrt_nonneg (y/b)))
      hm.le hw.le hmw
    simp only [smul_eq_mul,root_power hx',root_power hy'] at he
    exact he
  have he : plane β a b x y = (m*√(x/a)+w*√(y/b))^2 + m*w*(√(x/a)-√(y/b))^2 := by
    change m*(x/a)+w*(y/b) = _
    calc
      _ = (m+w)*(m*(√(x/a))^2+w*(√(y/b))^2) := by
        rw [hmw,one_mul,Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le]
      _ = _ := by ring
  rw [he]
  linarith only [hz]

theorem plane_eq (β : ℝ) (ha : 0 < a) (hb : 0 < b) : plane β a b a b = 1 := by
  rw [plane,div_self ha.ne',div_self hb.ne',mul_one,mul_one,mix_add β ha hb]

theorem plane_lower (hβ : 0 < β) (hβ' : 2*β ≤ 1) (ha : 0 < a) (hb : 0 < b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powMean β x y / powMean β a b ≤ plane β a b x y :=
  sub_nonneg.mp ((mul_nonneg (mul_pos (mix_pos β ha hb) (mix_pos β hb ha)).le
    (sq_nonneg _)).trans (mix_tangent hβ hβ' ha hb hx hy))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem roots_differ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    (x-y)^2 ≤ 4*(√x-√y)^2 := by
  have hs : (√x+√y)^2 ≤ 4 := by
    nlinarith [sq_nonneg (√x-√y),Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  have he : x-y = (√x+√y)*(√x-√y) := by
    linarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem skew_differ {x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ a) (hy' : y ≤ b)
    (ha' : a ≤ D*x) (hb' : b ≤ D*y) :
    (skew x y-skew a b)^2 ≤ D^2 * (4*(√(x/a)-√(y/b))^2) := by
  have he : skew x y-skew a b = 2*a*b/((x+y)*(a+b))*(x/a-y/b) := by
    unfold skew;field_simp;ring
  have hw : 2*a*b/((x+y)*(a+b)) ≤ D := by
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    have hh : a+b ≤ D*(x+y) := by rw [mul_add];exact add_le_add ha' hb'
    exact (show 2*a*b ≤ (a+b)*(a+b) by nlinarith [sq_nonneg a,sq_nonneg b]).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [he,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw _)
    (roots_differ (div_pos hx ha) (div_pos hy hb) ((div_le_one ha).mpr hx')
      ((div_le_one hb).mpr hy')) (by positivity) (by positivity)

def moveK (C : ℝ) := (4*C^2)^2 * 4 * (2*C^2)^2
theorem moveK_nn (C : ℝ) : 0 ≤ moveK C := by unfold moveK;positivity

theorem skew_shift (hβ : 0 < β) (hβ' : 2*β ≤ 1) (hC : 1 ≤ C)
    {x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ a) (hy' : y ≤ b) (ha' : a ≤ 4*C^2*x) (hb' : b ≤ 4*C^2*y)
    (ha'' : a ≤ C^2*b) (hb'' : b ≤ C^2*a) :
    (skew x y-skew a b)^2 ≤ moveK C*(plane β a b x y - powMean β x y / powMean β a b) := by
  have hc := zero_lt_one.trans_le hC
  have h₁ := mix_lb hβ (by linarith) hC ha hb hb''
  have h₂ := mix_lb hβ (by linarith) hC hb ha ha''
  have hw := mul_le_mul h₁ h₂ (by positivity) (mix_pos β ha hb).le
  rw [← sq,div_pow,one_pow] at hw
  have ht := (mul_le_mul_of_nonneg_right hw
    (sq_nonneg (√(x/a)-√(y/b)))).trans (mix_tangent hβ hβ' ha hb hx hy)
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at ht
  refine (skew_differ ha hb hx hy hx' hy' ha' hb').trans ?_
  rw [moveK,mul_assoc _ ((2*C^2)^2),mul_assoc ((4*C^2)^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num)) (sq_nonneg _)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def jump (v c : ℝ) := 1-c/v

theorem tangent_one (ha : 0 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a^d ≤ 1+d*(a-1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hd (sub_nonneg.mpr hd')
    ha zero_le_one (by ring)
  rw [Real.one_rpow,mul_one] at h
  linarith only [h]

theorem tangent_power (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    c^d + d * (a^d * jump a c) ≤ a^d := by
  have he := tangent_one (div_nonneg hc ha.le) hd hd'
  rw [Real.div_rpow hc ha.le,div_le_iff₀ (by positivity)] at he
  unfold jump
  linarith only [he]

theorem skew_order (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C)
    (hb : 0 < b) (hab : b ≤ a) (h : a ≤ C^2*b) :
    (skew (a^β) (b^β))^2 ≤ 4*C^4*β^2 * (skew a b)^2 := by
  have ha := hb.trans_le hab
  have h₁ : 0 ≤ skew (a^β) (b^β) :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hab hβ.le)) (by positivity)
  have h₂ : 0 ≤ skew a b := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have h₃ : skew (a^β) (b^β) ≤ β*(2*C^2)*skew a b := by
    calc
      _ ≤ (a/b)^β-1 := by
        rw [skew,Real.div_rpow ha.le hb.le,div_sub_one (by positivity)]
        exact div_le_div_of_nonneg_left
          (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hab hβ.le)) (by positivity)
          (le_add_of_nonneg_left (by positivity))
      _ ≤ β*(a/b-1) := by linarith only [tangent_one (div_pos ha hb).le hβ.le hβ']
      _ = β*(a/b+1)*skew a b := by
        unfold skew;field_simp
      _ ≤ _ := by
        have hz : a/b ≤ C^2 := (div_le_iff₀ hb).mpr h
        have hh : a/b+1 ≤ 2*C^2 := by linarith [one_le_pow₀ (n:=2) hC]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hβ.le) h₂
  exact (pow_le_pow_left₀ h₁ h₃ 2).trans_eq (by ring)

theorem skew_low (hβ : 0 < β) (hβ' : β ≤ 1) (hC : 1 ≤ C)
    (ha : 0 < a) (hb : 0 < b) (h₁ : a ≤ C^2*b) (h₂ : b ≤ C^2*a) :
    (skew (a^β) (b^β))^2 ≤ 4*C^4*β^2 * (skew a b)^2 := by
  rcases le_total b a with h|h
  · exact skew_order hβ hβ' hC hb h h₁
  have hs (x y : ℝ) : skew x y = -skew y x := by
    unfold skew;rw [add_comm x y,← neg_div,neg_sub]
  rw [hs (a^β),neg_sq,hs a,neg_sq]
  exact skew_order hβ hβ' hC ha h h₂

theorem geom_gap (h : Window L U β d n k) (ha : 0 < a) (hb : 0 < b) :
    (powMean β a b)^d * (1-(skew (a^β) (b^β))^2) ≤ (a^d+b^d)/2 := by
  let v := powMean β a b
  have hv : 0 < v := mean_pos β ha hb
  let z := 1 - (skew (a^β) (b^β))^2
  have hz : z ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hz' : 0 < z := by
    unfold z skew
    rw [sub_pos,div_pow,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (Real.rpow_pos_of_pos ha β) (Real.rpow_pos_of_pos hb β)]
  have he : (v^β)^2*z = a^β*b^β := by
    unfold z v skew
    rw [mean_eq h.bp ha.le hb.le]
    field_simp;ring
  have hh := congrArg (· ^ (d/β)) he
  have eh : β*(d/β) = d := by have := h.bp;field_simp
  rw [Real.mul_rpow (by positivity) hz'.le,pow_two,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hv.le,eh,← sq] at hh
  have hx := Real.rpow_le_rpow_of_exponent_ge hz' hz
    (show d/β ≤ 2 by linarith [h.dfrac.2])
  rw [Real.rpow_two] at hx
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul ha.le,
    ← Real.rpow_mul hb.le,eh] at hh
  apply le_of_sq_le_sq _ (by positivity)
  change (v^d*z)^2 ≤ _
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    (hh.trans_le (by nlinarith only [sq_nonneg (a^d-b^d)]))

theorem low_gap (h : Window L U β d n k) (hC : 1 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (h₁ : a ≤ C^2*b) (h₂ : b ≤ C^2*a) :
    c^d + d*((powMean β a b)^d * jump (powMean β a b) c) ≤
    (a^d+b^d)/2 + 4*C^4*β^2 *((powMean β a b)^d * (skew a b)^2) := by
  refine (tangent_power (mean_pos β ha hb) hc h.dp.le h.d1).trans ?_
  have hw := skew_low h.bp (by linarith [h.bu]) hC ha hb h₁ h₂
  linarith only [geom_gap h ha hb, mul_le_mul_of_nonneg_left hw
    (Real.rpow_nonneg (mean_pos β ha hb).le d)]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def residual (β a b : ℝ) (A B : ℝ → ℝ) (s : ℝ) :=
  plane β a b (A s) (B s) - bridge β A B s / powMean β a b

theorem res_int (β a b : ℝ) (hA : Ladder A) (hB : Ladder B) (hP : Ladder (bridge β A B)) :
    Integrable (residual β a b A B) (seg 1) :=
  (((hA.int.div_const a).const_mul (mix β a b)).add
    ((hB.int.div_const b).const_mul (mix β b a))).sub (hP.int.div_const _)

theorem res_nn (h : Window L U β d n k) (ha : 0 < a) (hb : 0 < b)
    (hA : Ladder A) (hB : Ladder B) :
    0 ≤ᵐ[seg 1] residual β a b A B := by
  filter_upwards [on_seg] with s hs
  exact sub_nonneg.mpr
    (plane_lower h.bp (by linarith [h.bu]) ha hb (hA.pos _ hs) (hB.pos _ hs))

theorem prefix_res (β a b s : ℝ) (hA : Ladder A) (hB : Ladder B)
    (hP : Ladder (bridge β A B)) :
    (∫ u in Iic s, residual β a b A B u ∂seg 1) =
      plane β a b (prefixH A s) (prefixH B s) - prefixH (bridge β A B) s / powMean β a b := by
  have hi := ((hA.int.div_const a).const_mul (mix β a b)).integrableOn (s:=Iic s)
  have hj := ((hB.int.div_const b).const_mul (mix β b a)).integrableOn (s:=Iic s)
  have hk := (hP.int.div_const (powMean β a b)).integrableOn (s:=Iic s)
  have hh : IntegrableOn (fun x => mix β a b*(A x/a)+mix β b a*(B x/b)) (Iic s) (seg 1) :=
    hi.add hj
  unfold residual plane prefixH
  rw [integral_sub hh hk,integral_add hi hj,integral_const_mul,integral_const_mul,
    integral_div,integral_div,integral_div]

theorem prefix_plane (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ u in Iic s, residual β (prefixH A s) (prefixH B s) A B u ∂seg 1) =
      jump (powMean β (prefixH A s) (prefixH B s)) (prefixH (bridge β A B) s) := by
  rw [prefix_res _ _ _ _ hA hB (bridge_ladder h.bp (by linarith [h.bu]) hA hB),
    plane_eq β (hA.pre_pos hs) (hB.pre_pos hs)]
  rfl

theorem jump_nn (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ jump (powMean β (prefixH A s) (prefixH B s)) (prefixH (bridge β A B) s) := by
  rw [← prefix_plane h hA hB hs]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (res_nn h (hA.pre_pos hs) (hB.pre_pos hs) hA hB))

theorem bridge_prefix_le (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    prefixH (bridge β A B) s ≤ powMean β (prefixH A s) (prefixH B s) :=
  (div_le_one (mean_pos β (hA.pre_pos hs) (hB.pre_pos hs))).mp
    (sub_nonneg.mp (jump_nn h hA hB hs))

theorem plane_change (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : s ≤ t) :
    plane β (prefixH A t) (prefixH B t) (prefixH A s) (prefixH B s) -
      powMean β (prefixH A s) (prefixH B s) / powMean β (prefixH A t) (prefixH B t) ≤
      jump (powMean β (prefixH A t) (prefixH B t)) (prefixH (bridge β A B) t) := by
  have hP := bridge_ladder h.bp (by linarith [h.bu]) hA hB
  have ha := hA.pre_pos ht
  have hb := hB.pre_pos ht
  rw [← prefix_plane h hA hB ht]
  refine le_trans ?_ (setIntegral_mono_set (res_int β _ _ hA hB hP).integrableOn
    (ae_restrict_of_ae (res_nn h ha hb hA hB)) (Eventually.of_forall
      (show ∀ x, x ∈ Iic s → x ∈ Iic t from fun _ hx => (mem_Iic.mp hx).trans hst)))
  rw [prefix_res β _ _ _ hA hB hP]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (bridge_prefix_le h hA hB hs) (mean_pos β ha hb).le) _

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem pre_grows (hA : Ladder A) (hst : s ≤ t) : prefixH A s ≤ prefixH A t :=
  setIntegral_mono_set hA.int.integrableOn (ae_restrict_of_ae hA.nn)
    (Eventually.of_forall (show ∀ x, x ∈ Iic s → x ∈ Iic t from
      fun _ hx => (mem_Iic.mp hx).trans hst))

theorem Cover.ratio (hA : Cover C β d A) (hB : Cover C β d B) (hC : 1 ≤ C)
    (hs : s ∈ Ioo (0:ℝ) 1) : prefixH A s ≤ C^2 * prefixH B s := by
  have hc := zero_lt_one.trans_le hC
  refine (hA.bounds _ hs).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB.bounds _ hs).1 (sq_nonneg C))
  field_simp
  exact le_rfl

theorem Cover.dbl (hA : Cover C β d A) (h : Window L U β d n k)
    (hC : 1 ≤ C) (hs : s ∈ Ioo (0:ℝ) 1) (hf : 2*s < 1) :
    prefixH A (2*s) ≤ 4*C^2 * prefixH A s := by
  have hc := zero_lt_one.trans_le hC
  have hp := hs.1
  have he : (2:ℝ)^(β/(β-d)) ≤ 4 := by
    rw [← h.spread_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h.spread_max).trans
      (by norm_num [Real.rpow_two])
  refine (hA.bounds _ ⟨by positivity,hf⟩).2.trans ?_
  rw [Real.mul_rpow (by norm_num) hp.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity))
    hc.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA.bounds _ hs).1 (by positivity))
  field_simp
  exact le_rfl

theorem Cover.half_lb (hA : Cover C β d A) (h : Window L U β d n k)
    (hC : 1 ≤ C) (hs : s ∈ Ioo (0:ℝ) 1) (hf : 1 ≤ 2*s) :
    1/(4*C) ≤ prefixH A s := by
  have hc := zero_lt_one.trans_le hC
  have he := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le h.spread_max
  rw [Real.rpow_two,h.spread_inv] at he
  have hz : 1/4 ≤ s^(β/(β-d)) := le_trans (by nlinarith [hs.1] : 1/4 ≤ s^2) he
  apply le_trans _ (hA.bounds _ hs).1
  rw [show 1/(4*C)=1/C*(1/4) by ring]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

def skewAt (A B : ℝ → ℝ) (s : ℝ) := skew (prefixH A s) (prefixH B s)
def avgAt (β : ℝ) (A B : ℝ → ℝ) (s : ℝ) := powMean β (prefixH A s) (prefixH B s)
def jumpAt (β : ℝ) (A B : ℝ → ℝ) (s : ℝ) :=
  jump (avgAt β A B s) (prefixH (bridge β A B) s)

theorem cover_slide (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B)
    (hs : s ∈ Ioo (0:ℝ) 1) (hf : 2*s < 1) :
    (skewAt A B s-skewAt A B (2*s))^2 ≤ moveK C * jumpAt β A B (2*s) := by
  have ht : 2*s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hf⟩
  have hst : s ≤ 2*s := by linarith [hs.1]
  have ha := hA.ladder
  have hb := hB.ladder
  exact (skew_shift h.bp (by linarith [h.bu]) hC
    (ha.pre_pos ht) (hb.pre_pos ht) (ha.pre_pos hs) (hb.pre_pos hs)
    (pre_grows ha hst) (pre_grows hb hst) (hA.dbl h hC hs hf) (hB.dbl h hC hs hf)
    (hA.ratio hB hC ht) (hB.ratio hA hC ht)).trans
    (mul_le_mul_of_nonneg_left (plane_change h ha hb hs ht hst) (moveK_nn C))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def weighted (β d : ℝ) (A B : ℝ → ℝ) (s : ℝ) :=
  avgAt β A B s ^ d * (skewAt A B s)^2
def penalty (β d : ℝ) (A B : ℝ → ℝ) (s : ℝ) :=
  avgAt β A B s ^ d * jumpAt β A B s
def costAt (d n k : ℝ) (A : ℝ → ℝ) (s : ℝ) :=
  (prefixH A s)^d + k*(prefixH A s)^n

theorem pre_int (hA : Ladder A) (hd : 0 ≤ d) :
    Integrable (fun s => (prefixH A s)^d) (seg 1) := by
  apply (integrable_const ((∫ s, A s ∂seg 1)^d)).mono'
    (hA.pre_cont.measurable.pow_const _).aestronglyMeasurable
  filter_upwards [on_seg] with s hs
  have hp := hA.pre_pos hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow hp.le (setIntegral_le_integral hA.int hA.nn) hd

theorem cost_int (h : Window L U β d n k) (hA : Ladder A) :
    Integrable (costAt d n k A) (seg 1) :=
  (pre_int hA h.dp.le).add ((pre_int hA (zero_le_one.trans h.n1.le)).const_mul _)

theorem avg_pos (β : ℝ) (hA : Ladder A) (hB : Ladder B) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < avgAt β A B s := mean_pos β (hA.pre_pos hs) (hB.pre_pos hs)

theorem avg_meas (β : ℝ) (hA : Ladder A) (hB : Ladder B) :
    Measurable (avgAt β A B) :=
  (((hA.pre_cont.measurable.pow_const β).add (hB.pre_cont.measurable.pow_const β)).div_const
    _).pow_const _

theorem avg_int (hβ : 0 < β) (hβ' : β ≤ 1) (hd : 0 ≤ d) (hA : Ladder A) (hB : Ladder B) :
    Integrable (fun s => avgAt β A B s ^ d) (seg 1) := by
  apply (pre_int (hA.mid hB) hd).mono' ((avg_meas β hA hB).pow_const _).aestronglyMeasurable
  filter_upwards [on_seg] with s hs
  have hp := avg_pos β hA hB hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),hA.pre_mid hB]
  exact Real.rpow_le_rpow hp.le (mean_le hβ hβ' (hA.pre_pos hs) (hB.pre_pos hs)) hd

theorem weighted_nn (β d : ℝ) (hA : Ladder A) (hB : Ladder B) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ weighted β d A B s :=
  mul_nonneg (Real.rpow_nonneg (avg_pos β hA hB hs).le _) (sq_nonneg _)

theorem weighted_int (hβ : 0 < β) (hβ' : β ≤ 1) (hd : 0 ≤ d) (hA : Ladder A) (hB : Ladder B) :
    Integrable (weighted β d A B) (seg 1) := by
  have ha := hA.pre_cont.measurable
  have hb := hB.pre_cont.measurable
  have hr : Measurable (skewAt A B) := (ha.sub hb).div (ha.add hb)
  have hm : Measurable (weighted β d A B) :=
    ((avg_meas β hA hB).pow_const d).mul (hr.pow_const _)
  apply (avg_int hβ hβ' hd hA hB).mono' hm.aestronglyMeasurable
  filter_upwards [on_seg] with s hs
  rw [Real.norm_of_nonneg (weighted_nn β d hA hB hs)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (avg_pos β hA hB hs).le d)
    (skew_sq (hA.pre_pos hs) (hB.pre_pos hs))

theorem penalty_nn (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B)
    (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ penalty β d A B s :=
  mul_nonneg (Real.rpow_nonneg (avg_pos β hA hB hs).le _) (jump_nn h hA hB hs)

theorem penalty_int (h : Window L U β d n k) (hA : Ladder A) (hB : Ladder B) :
    Integrable (penalty β d A B) (seg 1) := by
  have hβ : β ≤ 1 := by linarith [h.bu]
  have hp := bridge_ladder h.bp hβ hA hB
  have ha := avg_meas β hA hB
  have hm : Measurable (penalty β d A B) :=
    (ha.pow_const d).mul (measurable_const.sub (hp.pre_cont.measurable.div ha))
  apply (avg_int h.bp hβ h.dp.le hA hB).mono' hm.aestronglyMeasurable
  filter_upwards [on_seg] with s hs
  rw [Real.norm_of_nonneg (penalty_nn h hA hB hs)]
  have hv := avg_pos β hA hB hs
  exact mul_le_of_le_one_right (Real.rpow_nonneg hv.le d)
    (sub_le_self _ (div_pos (hp.pre_pos hs) hv).le)

theorem weighted_pos (hβ : 0 < β) (hβ' : β ≤ 1) (hd : 0 ≤ d) (hA : Ladder A)
    (hB : Ladder B) (hne : ¬A =ᵐ[seg 1] B) :
    0 < ∫ s, weighted β d A B s ∂seg 1 := by
  have hn : 0 ≤ᵐ[seg 1] weighted β d A B := on_seg.mono fun _ hs => weighted_nn β d hA hB hs
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (weighted_int hβ hβ' hd hA hB)).mp he.symm
  apply hne
  apply hA.pre_inj hB
  filter_upwards [on_seg,hz] with s hs heq
  have hp := Real.rpow_pos_of_pos (avg_pos β hA hB hs) d
  have hh := sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hp.ne')
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right
    (add_pos (hA.pre_pos hs) (hB.pre_pos hs)).ne')

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def outerK (U C : ℝ) := (4*C)^U
theorem outerK_pos (U : ℝ) (hC : 1 ≤ C) : 0 < outerK U C :=
  Real.rpow_pos_of_pos (by linarith) _

theorem weighted_outer (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B)
    (hs : s ∈ Ioo (0:ℝ) 1) (hf : 1 ≤ 2*s) :
    weighted β d A B s ≤ outerK U C * weighted β n A B s := by
  have hv := avg_pos β hA.ladder hB.ladder hs
  have hc : 0 < 4*C := by linarith
  have hm : 1/(4*C) ≤ avgAt β A B s := by
    have hp := one_div_pos.mpr hc
    exact (mean_self h.bp hp).symm.trans_le (mean_mono h.bp hp.le hp.le
      (hA.half_lb h hC hs hf) (hB.half_lb h hC hs hf))
  have he : (avgAt β A B s)⁻¹ ≤ 4*C := by
    rw [one_div,inv_le_iff_one_le_mul₀ hc] at hm
    rw [inv_le_iff_one_le_mul₀ hv,mul_comm]
    exact hm
  have hz : avgAt β A B s ^ d ≤ outerK U C * avgAt β A B s ^ n := by
    rw [← div_le_iff₀ (by positivity),← Real.rpow_sub hv,show d-n=-(n-d) by ring,
      Real.rpow_neg hv.le,← Real.inv_rpow hv.le]
    exact (Real.rpow_le_rpow (by positivity) he (by linarith [h.d1,h.n1] : 0 ≤ n-d)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [h.nu,h.dp]))
  rw [weighted,weighted,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

theorem weighted_inner (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B)
    (hs : s ∈ Ioo (0:ℝ) 1) (hf : 2*s < 1) :
    weighted β d A B s ≤ (3/2)*weighted β d A B (2*s)+
      (3*moveK C)*penalty β d A B (2*s) := by
  have ht : 2*s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hf⟩
  have hst : s ≤ 2*s := by linarith [hs.1]
  have ha := hA.ladder
  have hb := hB.ladder
  have hw := Real.rpow_le_rpow (avg_pos β ha hb hs).le
    (mean_mono h.bp (ha.pre_pos hs).le (hb.pre_pos hs).le
      (pre_grows ha hst) (pre_grows hb hst)) h.dp.le
  have hr : (skewAt A B s)^2 ≤ (3/2)*(skewAt A B (2*s))^2 +
      (3*moveK C)*jumpAt β A B (2*s) := by
    linarith only [cover_slide h hC hA hB hs hf,
      sq_nonneg (2*skewAt A B s - 3*skewAt A B (2*s))]
  unfold weighted penalty
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left hr
    (Real.rpow_nonneg (avg_pos β ha hb ht).le d)).trans_eq ?_
  ring

theorem weighted_dyad (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B) :
    (∫ s, weighted β d A B s ∂seg 1) ≤
      4*outerK U C*(∫ s, weighted β n A B s ∂seg 1) +
      6*moveK C*(∫ s, penalty β d A B s ∂seg 1) := by
  have hβ : β ≤ 1 := by linarith [h.bu]
  have ha := hA.ladder
  have hb := hB.ladder
  have hw := weighted_int h.bp hβ h.dp.le ha hb
  have hv := weighted_int h.bp hβ (zero_le_one.trans h.n1.le) ha hb
  have hj := penalty_int h ha hb
  have h₁ := hw.const_mul (3/2 : ℝ)
  have h₂ := hj.const_mul (3*moveK C)
  have hi : Integrable (fun s => (3/2)*weighted β d A B s + (3*moveK C)*penalty β d A B s)
      (seg 1) := h₁.add h₂
  have he := pushed_bound hw hi (hv.const_mul (outerK U C))
    (fun _ hs => add_nonneg (mul_nonneg (by norm_num) (weighted_nn β d ha hb hs))
      (mul_nonneg (mul_nonneg (by norm_num) (moveK_nn C)) (penalty_nn h ha hb hs)))
    (fun _ hs => mul_nonneg (outerK_pos U hC).le (weighted_nn β n ha hb hs))
    (fun _ hs => weighted_inner h hC hA hB hs)
    (fun _ hs => weighted_outer h hC hA hB hs)
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at he
  linarith only [he]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem point_cost (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B) (hs : s ∈ Ioo (0:ℝ) 1) :
    costAt d n k (bridge β A B) s + d*penalty β d A B s + (k/4)*weighted β n A B s ≤
      (costAt d n k A s + costAt d n k B s)/2 + (4*C^4*β^2)*weighted β d A B s := by
  have ha := hA.ladder
  have hb := hB.ladder
  have hp := bridge_ladder h.bp (by linarith [h.bu]) ha hb
  have hl := low_gap h hC (ha.pre_pos hs) (hb.pre_pos hs) (hp.pre_pos hs).le
    (hA.ratio hB hC hs) (hB.ratio hA hC hs)
  have hh := high_gap h (ha.pre_pos hs) (hb.pre_pos hs) (hp.pre_pos hs).le
    (bridge_prefix_le h ha hb hs)
  unfold costAt weighted penalty jumpAt avgAt skewAt
  linarith only [hl,mul_le_mul_of_nonneg_left hh h.kp.le]

theorem integrated_cost (h : Window L U β d n k) (hC : 1 ≤ C)
    (hA : Cover C β d A) (hB : Cover C β d B) :
    LayerCost d n k (bridge β A B) + d*(∫ s, penalty β d A B s ∂seg 1) +
      (k/4)*(∫ s, weighted β n A B s ∂seg 1) ≤
      (LayerCost d n k A + LayerCost d n k B)/2 +
      (4*C^4*β^2)*(∫ s, weighted β d A B s ∂seg 1) := by
  have hβ : β ≤ 1 := by linarith [h.bu]
  have ha := hA.ladder
  have hb := hB.ladder
  have hP := bridge_ladder h.bp hβ ha hb
  have hP' := cost_int h hP
  have hA' := cost_int h ha
  have hB' := cost_int h hb
  have hJ := (penalty_int h ha hb).const_mul d
  have hV := (weighted_int h.bp hβ (zero_le_one.trans h.n1.le) ha hb).const_mul (k/4)
  have hW := (weighted_int h.bp hβ h.dp.le ha hb).const_mul (4*C^4*β^2)
  have hF : Integrable (fun s => costAt d n k (bridge β A B) s + d*penalty β d A B s) (seg 1) :=
    hP'.add hJ
  have hG : Integrable (fun s => (costAt d n k A s + costAt d n k B s)/2) (seg 1) :=
    (hA'.add hB').div_const 2
  have he : (∫ s, costAt d n k (bridge β A B) s + d*penalty β d A B s +
      (k/4)*weighted β n A B s ∂seg 1) ≤ (∫ s, (costAt d n k A s + costAt d n k B s)/2 +
      (4*C^4*β^2)*weighted β d A B s ∂seg 1) := by
    apply integral_mono_ae (hF.add hV) (hG.add hW)
    exact on_seg.mono fun _ hs => point_cost h hC hA hB hs
  rw [integral_add hF hV,integral_add hP' hJ,integral_add hG hW,integral_div,
    integral_add hA' hB',integral_const_mul,integral_const_mul,integral_const_mul] at he
  exact he

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def costCut (U C : ℝ) :=
  min (1/(64*C^4*U*outerK U C)) (1/(24*C^4*U*moveK C))

theorem costCut_pos (hU : 0 < U) (hC : 1 ≤ C) : 0 < costCut U C := by
  have hc := zero_lt_one.trans_le hC
  have ho := outerK_pos U hC
  have hm : 0 < moveK C := by unfold moveK;positivity
  unfold costCut;positivity

theorem cost_coeff (h : Window L U β d n k) (hC : 1 ≤ C) (hb : β < costCut U C) :
    (4*C^4*β^2)*(4*outerK U C) < k/4 ∧ (4*C^4*β^2)*(6*moveK C) < d := by
  have hc := zero_lt_one.trans_le hC
  have hu := h.up
  have ho := outerK_pos U hC
  have hm : 0 < moveK C := by unfold moveK;positivity
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  constructor
  · have h₃ := (div_le_iff₀ hu).mp h.kl
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [h₃,mul_lt_mul_of_pos_left h₁ h.bp]
  · have h₃ := (div_le_iff₀ h.dp).mp h.du
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [h₃,mul_lt_mul_of_pos_left h₂ h.bp]

theorem cost_absorb (h : Window L U β d n k) (hC : 1 ≤ C) (hb : β < costCut U C)
    {W V J : ℝ} (hv : 0 < V) (hj : 0 ≤ J)
    (hw : W ≤ 4*outerK U C*V + 6*moveK C*J) :
    (4*C^4*β^2)*W < d*J+(k/4)*V := by
  obtain ⟨h₁,h₂⟩ := cost_coeff h hC hb
  linarith only [mul_lt_mul_of_pos_right h₁ hv,mul_le_mul_of_nonneg_right h₂.le hj,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*C^4*β^2)]

theorem strict_cost : StrictCostResult := by
  intro L U C hL hU hC
  refine ⟨costCut U C,costCut_pos (by linarith) hC,?_⟩
  intro β d n k A B h hb hA hB hne
  have ha := hA.ladder
  have hg := hB.ladder
  have hv := weighted_pos h.bp (by linarith [h.bu]) (zero_le_one.trans h.n1.le) ha hg hne
  have hj : 0 ≤ ∫ s, penalty β d A B s ∂seg 1 :=
    integral_nonneg_of_ae (on_seg.mono fun _ hs => penalty_nn h ha hg hs)
  have hw := cost_absorb h hC hb hv hj (weighted_dyad h hC hA hB)
  linarith only [hw,integrated_cost h hC hA hB]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def test (p c : ℝ) (A : ℝ → ℝ) : Profile 2 := P2Mass.amplitude (c^p) (layer 2 A)

theorem candidate_test (hp : 1 < p) (hp' : p < 2) (hq : 4 < q)
    (hc : 0 < c) (a : Ladder A) : Candidate p q (test p c A) := by
  obtain ⟨hn,hm,ht,hz⟩ := (layer_candidate (show 1 ≤ 2 by decide) hp hp' hq a).1
  refine ⟨?_,hm.const_mul _,ht.const_mul _,?_⟩
  · filter_upwards [hn] with x hx
    exact mul_nonneg (Real.rpow_nonneg hc.le _) hx
  intro h
  apply hz
  filter_upwards [h] with x hx
  exact (mul_eq_zero.mp (show c^p * layer 2 A x = 0 from hx)).resolve_left (by positivity)

theorem act_test (p c β : ℝ) (A : ℝ → ℝ) :
    act (2-2*β) (test p c A) = (c^p)^2 * act (2-2*β) (layer 2 A) := by
  unfold act pairEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  unfold pairIntegrand test P2Mass.amplitude
  ring

theorem charge_test (hp : 1 < p) (hp' : p < 2) (hq : 4 < q)
    (hc : 0 < c) (hk : c^(q-2) = k) (a : Ladder A) :
    charge p q (test p c A) = c^2/p * LayerCost (2/p-1) (q/p-1) k A := by
  have hp₀ := zero_lt_one.trans hp
  have hq₀ : 0 < q := by linarith
  have hN : 1 ≤ 2 := by decide
  have hm := (one_lt_div hp₀).mpr hp'
  have hn := (one_lt_div hp₀).mpr (show p < q by linarith)
  have hi := (layer_power hN hm a).2
  have hj := (layer_power hN hn a).2
  have h₁ := (a.moments hN (zero_lt_one.trans hm)).2 hi
  have h₂ := (a.moments hN (zero_lt_one.trans hn)).2 hj
  have h₃ : c^q = k*c^2 := by
    rw [← hk,← Real.rpow_two,← Real.rpow_add hc,sub_add_cancel]
  have h₄ : LayerCost (2/p-1) (q/p-1) k A =
      (∫ s, weight (2/p) A s ∂seg 1) + k*∫ s, weight (q/p) A s ∂seg 1 := by
    change (∫ s, weight (2/p) A s + k * weight (q/p) A s ∂seg 1) = _
    rw [integral_add hi (hj.const_mul _),integral_const_mul]
  rw [charge,test,P2Mass.localLq_amplitude _ _ (by positivity),
    P2Mass.localLq_amplitude _ _ (by positivity),
    ← Real.rpow_mul hc.le,← Real.rpow_mul hc.le,
    mul_div_cancel₀ _ hp₀.ne',mul_div_cancel₀ _ hp₀.ne',
    Real.rpow_two,h₁,h₂,h₃,h₄]
  field_simp

theorem charge_nn (p : ℝ) (hq : 0 < q) (f : Profile 2) :
    0 ≤ charge p q f := by
  exact add_nonneg (div_nonneg (localLq_nonneg _ _) (by norm_num)) (div_nonneg (localLq_nonneg _ _) hq.le)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

def level (β p q : ℝ) (u : Profile 2) := (normalizingAmplitude (par β p q) u)⁻¹

theorem level_same (hu : Ground β p q u) (hv : Ground β p q v) :
    level β p q u = level β p q v := by
  have ha := hu.common_massL2 hv
  have hb := hu.common_localLq hv
  unfold level normalizingAmplitude
  rw [ha,hb]

theorem level_pos (hu : Ground β p q u) : 0 < level β p q u := inv_pos.mpr (amp_pos hu)

theorem level_power (hu : Ground β p q u) : (level β p q u)^(q-2) = costRatio q u := by
  rw [level,Real.inv_rpow (amp_pos hu).le,amp_root hu,inv_inv]

def Captured (p c : ℝ) (u : Profile 2) (A : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ test p c A =ᵐ[volume] dilate t (src p u)

theorem captured (hu : Ground β p q u) (hm : 0 < ∫ x, density β p q u x)
    (hl : dilate ((∫ x, density β p q u x)^(-(2:ℝ)⁻¹)) (density β p q u)
      =ᵐ[volume] layer 2 A) :
    Captured p (level β p q u) u A := by
  let t := (∫ x, density β p q u x)^(-(2:ℝ)⁻¹)
  let r := normalizingRadius (par β p q) u
  have ht : 0 < t := Real.rpow_pos_of_pos hm _
  have hr : 0 < r := radius_pos hu
  have hc := amp_pos hu
  refine ⟨t*r⁻¹,by positivity,?_⟩
  filter_upwards [hl] with x hx
  change density β p q u (t⁻¹ • x) = layer 2 A x at hx
  change (level β p q u)^p * layer 2 A x = absPow p u ((t*r⁻¹)⁻¹ • x)
  rw [← hx,density,absPow,normalizedProfile_apply,abs_mul,abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _),level,Real.inv_rpow hc.le,← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne',one_mul,
    mul_inv_rev,inv_inv,← smul_smul]
  rfl

theorem captured_eq (hu : Ground β p q u) (hv : Ground β p q v)
    (ha : Captured p c u A) (hb : Captured p c v B) (he : A =ᵐ[seg 1] B) :
    u =ᵐ[volume] v := by
  obtain ⟨s,hs,h₁⟩ := ha
  obtain ⟨t,ht,h₂⟩ := hb
  have hw : test p c A =ᵐ[volume] test p c B := by
    filter_upwards with x
    change c^p * layer 2 A x = c^p * layer 2 B x
    apply congrArg (fun y : ℝ => c^p*y)
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hh := h₁.symm.trans (hw.trans h₂)
  have hp0 := (ground_data hu).1
  have hq := charge_congr_ae (p:=p) (q:=q) hh
  rw [charge_dilate _ hs,charge_dilate _ ht,charge_src hp0 q (2-2*β),
    charge_src hp0 q (2-2*β),← hu.common_localEnergy hv] at hq
  have hst := mul_right_cancel₀ hu.localEnergy_pos.ne' hq
  have hst' : s = t := Real.rpow_left_injOn (show (2:ℝ) ≠ 0 by norm_num) hs.le ht.le (by simpa only [Real.rpow_two] using hst)
  rw [← hst'] at hh
  have hpre := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2)) hs.ne').ae_eq_comp hh
  filter_upwards [hpre,hu.isSolution.2.1,hv.isSolution.2.1] with x hx hn hm
  change absPow p u (s⁻¹ • (s • x)) = absPow p v (s⁻¹ • (s • x)) at hx
  simp only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul,absPow,abs_of_nonneg hn,abs_of_nonneg hm] at hx
  exact Real.rpow_left_injOn hp0.ne' hn hm hx

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem captured_inter (hu : Ground β p q u) (ha : Captured p c u A) :
    act (2-2*β) (test p c A) = bestCoef (2-2*β) p q u *
      charge p q (test p c A)^(1+(2-2*β)/(↑(2:ℕ):ℝ)) := by
  obtain ⟨t,ht,he⟩ := ha
  have hN : 0 < (↑(2:ℕ):ℝ) := by norm_num
  have hp : 0 < p := (ground_data hu).1
  have hz := hu.localEnergy_pos
  have ht' : dilate t (src p u) = src p (dilate t u) := rfl
  rw [act_congr_ae _ he,charge_congr_ae he,ht',act_src hu.isAdmissible (hu.isSolution.1.dilate ht),
    charge_src hp q (2-2*β),interaction_dilate _ _ ht,localEnergy_dilate _ _ ht,bestCoef]
  change t^((↑(2:ℕ):ℝ)+(2-2*β))*interaction (par β p q) u =
    interaction (par β p q) u/(localEnergy (par β p q) u)^(1+(2-2*β)/(↑(2:ℕ):ℝ)) *
      (t^2*localEnergy (par β p q) u)^(1+(2-2*β)/(↑(2:ℕ):ℝ))
  rw [ground_cost_scale ht hN,Real.mul_rpow (pow_pos ht _).le hz.le]
  have hne := (Real.rpow_pos_of_pos hz (1+(2-2*β)/(↑(2:ℕ):ℝ))).ne'
  field_simp

theorem strict_charge_drop (hC : 0 < C) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : c < (a+b)/2) :
    C*c^r < (C*a^r+C*b^r)/2 := by
  have hp := zero_lt_one.trans_le hr
  have hj := (convexOn_rpow hr).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have ht := Real.rpow_lt_rpow hc hw hp
  rw [show (a+b)/2 = 1/2*a+1/2*b by ring] at ht
  exact (mul_lt_mul_of_pos_left (ht.trans_le hj) hC).trans_eq (by ring)

theorem saturation (hu : Ground β p q u) (hv : Ground β p q v)
    (ha : Captured p c u A) (hb : Captured p c v B)
    (hp : 1 < p) (hp' : p < 2) (hq : 4 < q)
    (hc : 0 < c) (hk : c^(q-2)=k) (a : Ladder A) (b : Ladder B) (z : Ladder P)
    (hm : (act (2-2*β) (layer 2 A)+act (2-2*β) (layer 2 B))/2 ≤ act (2-2*β) (layer 2 P))
    (hl : LayerCost (2/p-1) (q/p-1) k P <
      (LayerCost (2/p-1) (q/p-1) k A + LayerCost (2/p-1) (q/p-1) k B)/2) :
    False := by
  have hw := ground_coefficient_ub hu (candidate_test hp hp' hq hc z)
  have ht : charge p q (test p c P) <
      (charge p q (test p c A) + charge p q (test p c B))/2 := by
    rw [charge_test hp hp' hq hc hk a,charge_test hp hp' hq hc hk b,charge_test hp hp' hq hc hk z]
    have hp₀ := zero_lt_one.trans hp
    exact (mul_lt_mul_of_pos_left hl (by positivity : 0 < c^2/p)).trans_eq (by ring)
  have hr : 1 ≤ 1+(2-2*β)/(↑(2:ℕ):ℝ) := by
    norm_num
    linarith [(ground_data hu).2.2.2.1]
  have hq' : 0 < q := by linarith
  have hlt := hw.trans_lt (strict_charge_drop (bestCoef_pos hu.isAdmissible hu) hr
    (charge_nn p hq' _) (charge_nn p hq' _) (charge_nn p hq' _) ht)
  rw [← captured_inter hu ha,bestCoef_same hu hv,← captured_inter hv hb,
    act_test,act_test,act_test] at hlt
  linarith only [hlt,mul_le_mul_of_nonneg_left hm (sq_nonneg (c^p))]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036

namespace Strict

def target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem target_of_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    target m.N m.alpha m.p m.q v := by
  obtain ⟨_,⟨⟨h2,hq⟩,hpos,hn,he⟩,⟨_,_,hP⟩,hmin⟩ := hv
  rw [pohozaev_eq_localEnergy] at hP
  refine ⟨⟨h2,hq,hn,hP⟩,hpos,he,?_⟩
  rintro w ⟨hw2,hwq,hwn,hwP⟩
  apply hmin w
  exact ⟨⟨hw2,hwq⟩,hwn,(pohozaev_eq_localEnergy m w).trans hwP⟩


theorem regime {N : ℕ} {α p q d Q : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ))
    (hd : d < 1-α/(N:ℝ)) (hQ : 4 < Q) (hp : 2-d < p) (hp' : p < 2) (hq : Q < q) :
    Parameters.IsAdmissible ⟨N,α,p,q⟩ := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  change 1 ≤ N ∧ 0 < α ∧ α < (N:ℝ) ∧ ((N:ℝ)+α)/(N:ℝ) < p ∧
    2*(N:ℝ)*p/((N:ℝ)+α) < q
  refine ⟨by omega,hα,hαN,?_,?_⟩
  · rw [add_div,div_self hn'.ne']
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hp' hn',mul_lt_mul_of_pos_left (hQ.trans hq) hn',
      mul_pos hα (show 0 < q by linarith)]

theorem global_step {N : ℕ} {α p q : ℝ}
    (hex : ∀ {a : Parameters}, a.IsAdmissible → ∃ u : Profile a.N, IsGroundState a u)
    (ha : Parameters.IsAdmissible ⟨N,α,p,q⟩)
    (hw : ∀ u v : Profile N, IsGroundState ⟨N,α,p,q⟩ u → centered u →
      IsGroundState ⟨N,α,p,q⟩ v → centered v → u =ᵐ[volume] v) :
    (∃ u : Profile N, target N α p q u) ∧
    (∀ u v : Profile N, target N α p q u → target N α p q v →
      ∃ a : Space N, ∀ᵐ x ∂volume, u x = v (x-a)) := by
  obtain ⟨f,hf⟩ := hex ha
  refine ⟨⟨f,target_of_ground hf⟩,?_⟩
  intro u v hu hv
  exact translate_unique_of_center (a := ⟨N,α,p,q⟩) (fun {_ _} => hw _ _)
    (ground_from_target ha hu) (ground_from_target ha hv)

end Strict
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}
open Height033
variable {A B P : ℝ → ℝ}

theorem pass_to_layers (hpre : PrefixResult) (hL : 2 < L) (hU : L ≤ U) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {β p q : ℝ} {u : Profile 2},
      Ground β p q u → p < 2 → centered u →
      Window L U β (2/p-1) (q/p-1) (costRatio q u) →
      ∃ A : ℝ → ℝ, Cover D β (2/p-1) A ∧ Captured p (level β p q u) u A := by
  have hw := fat_ge (show 0 ≤ U by linarith)
  obtain ⟨C,hC,hT⟩ := uniform_tails hL (hU.trans hw)
  obtain ⟨D,hD,hP⟩ := hpre hL (hU.trans hw) hC
  refine ⟨D,hD,?_⟩
  intro β p q u hu hp hc h
  have hf := density_normal hu hp hc h
  have ht := hT (h.mono hw) hf
  obtain ⟨A,ha,he⟩ := hP (h.mono hw) hf ht
  have hm := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le ht.mass
  exact ⟨A,ha,captured hu hm he⟩

theorem window_unique (hpre : PrefixResult) (hstrict : StrictCostResult) (hact : ActResult)
    (hL : 2 < L) (hU : L ≤ U) :
    ∃ b : ℝ, 0 < b ∧ ∀ {β p q : ℝ} {u v : Profile 2},
      β < b → 1 < p → p < 2 → 4 < q → Ground β p q u → centered u → Ground β p q v →
      centered v → Window L U β (2/p-1) (q/p-1) (costRatio q u) → u =ᵐ[volume] v := by
  obtain ⟨D,hD,hP⟩ := pass_to_layers hpre hL hU
  obtain ⟨b,hb,hs⟩ := hstrict hL hU hD
  refine ⟨b,hb,?_⟩
  intro β p q u v hβ hp hp' hq hu hc hv hv' h
  have hvw : Window L U β (2/p-1) (q/p-1) (costRatio q v) := by
    rw [← ratio_same hu hv]
    exact h
  obtain ⟨A,ha,ha'⟩ := hP hu hp' hc h
  obtain ⟨B,hb,hb'⟩ := hP hv hp' hv' hvw
  rw [← level_same hu hv] at hb'
  apply captured_eq hu hv ha' hb'
  by_contra hne
  have hℓ := hs h hβ ha hb hne
  obtain ⟨hz,hm⟩ := hact h.bp h.bu ha.ladder hb.ladder
  exact saturation hu hv ha' hb' hp hp' hq (level_pos hu) (level_power hu)
    ha.ladder hb.ladder hz hm hℓ

theorem sector_unique (hpre : PrefixResult) (hstrict : StrictCostResult) (hact : ActResult)
    {a₀ a₁ : ℝ} (h : Sector q a₀ a₁) :
    ∃ b : ℝ, 0 < b ∧ ∀ a e : ℝ, a₀ ≤ a → a ≤ a₁ → 0 < e → e < b →
      e < cut a₁ ∧ ∀ u v : Profile 2, Ground (e/2) (2-a*e) q u → centered u →
        Ground (e/2) (2-a*e) q v → centered v → u =ᵐ[volume] v := by
  obtain ⟨b,hb,hw⟩ := window_unique hpre hstrict hact h.hl h.hh.1
  refine ⟨min (cut a₁) (2*b),lt_min h.cut_pos (by positivity),?_⟩
  intro a e ha ha' he he'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he'
  obtain ⟨hp,hp',_⟩ := h.zone ha ha' he h₁
  refine ⟨h₁,?_⟩
  intro u v hu hc hv hv'
  exact hw (by linarith) hp hp' h.hq hu hc hv hv' (sector_window h ha ha' he h₁ hu)

end Height030
end
end

end Tf030Proof
