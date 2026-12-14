import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

def jp_poly (s : ℝ) := 92-748*s+2039*s^2-2332*s^3+1024*s^4

theorem jp_root : ∃ s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677, jp_poly s = 0 := by
  have hc : Continuous jp_poly := by unfold jp_poly; fun_prop
  have hl : jp_poly 0.495338848675 < 0 := by norm_num [jp_poly]
  have hu : 0 < jp_poly 0.495338848677 := by norm_num [jp_poly]
  exact intermediate_value_Ioo (by norm_num : (0.495338848675:ℝ) ≤ 0.495338848677)
    hc.continuousOn ⟨hl, hu⟩

theorem jp_b {s b : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677)
    (hb : b = 1/(4*s)) : 0.50470 ≤ b ∧ b ≤ 0.50471 := by
  have hs0 : 0 < s := by linarith [hs.1]
  rw [hb, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [hs.1, hs.2]

theorem jp_R {s b R : ℝ} (hs : 0 < s) (hb : b = 1/(4*s))
    (h0 : jp_poly s = 0) (hD : 0 < s^2+b+(1-s)*((1-s)*(1-b))-m)
    (hR : R = (s^2+b^2+((1-s)*(1-b))^2-m)/(s^2+b+(1-s)*((1-s)*(1-b))-m)) :
    R = 1-2*((1-s)*(1-b))*b/m := by
  rw [hR, div_eq_iff hD.ne']
  rw [hb]
  unfold m
  unfold jp_poly at h0
  linear_combination (norm := (field_simp; ring)) (-1/(400*s^2)) * h0

theorem jp_R_poly {s b R : ℝ} (hs : 0 < s) (hb : b = 1/(4*s))
    (hR : R = 1-2*((1-s)*(1-b))*b/m) :
    (25*s^2)*R = 8-40*s+57*s^2 := by
  rw [hR, hb]
  unfold m
  field_simp
  ring

theorem jp_den {s b : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677)
    (hb : b = 1/(4*s)) : s*(-2*(1-b)*b)-b*(2*(1-s)*(1-2*b)) ≠ 0 := by
  have hs0 : 0 < s := by linarith [hs.1]
  have he : s*(-2*(1-b)*b)-b*(2*(1-s)*(1-2*b)) = (2-5*s)/(8*s^2) := by
    rw [hb]
    field_simp
    ring
  rw [he]
  exact div_ne_zero (by linarith [hs.1]) (by positivity)

theorem jp_h_poly {s b R h : ℝ} (hs : 0 < s) (hb : b = 1/(4*s))
    (hR : R = 1-2*((1-s)*(1-b))*b/m)
    (he : h*(s*(-2*(1-b)*b)-b*(2*(1-s)*(1-2*b))) =
      b*(2*b-2*((1-s)*(1-b))*(1-s)-R*(1-(1-s)^2)) -
      s*(2*(1-R)*s-2*(1-s)*(1-b)^2+2*R*(1-s)*(1-b))) :
    (125*s-50)*h = -50+269*s-976*s^2+1806*s^3-1024*s^4 := by
  rw [hR, hb] at he
  unfold m at he
  linear_combination (norm := (field_simp; ring)) (-200*s^2)*he

theorem jp_C_poly {s b R h C : ℝ} (hs : 0 < s) (hb : b = 1/(4*s))
    (hR : R = 1-2*((1-s)*(1-b))*b/m)
    (hh : (125*s-50)*h = -50+269*s-976*s^2+1806*s^3-1024*s^4)
    (he : C*b = 2*(1-R)*s-2*(1-s)*(1-b)^2+2*R*(1-s)*(1-b)+h*(-2*(1-b)*b)) :
    (250*s^3-100*s^2)*C =
      64-800*s+4062*s^2-10987*s^3+16858*s^4-13368*s^5+4096*s^6 := by
  rw [hR, hb] at he
  unfold m at he
  linear_combination (norm := (field_simp; ring))
    (200*s^3*(5*s-2))*he + (s*(1-4*s))*hh

theorem jp_basic {s b R h C : ℝ} (hm : 4*s*b = 1)
    (hR : R = 1-2*((1-s)*(1-b))*b/m)
    (he : R*(s^2+b+(1-s)*((1-s)*(1-b))-m) = s^2+b^2+((1-s)*(1-b))^2-m) :
    basic R h C s 0 0 (1-b) = 0 := by
  unfold basic row m
  unfold m at hR he
  linear_combination -he + (h*(25/64))*hR - (C/4)*hm

theorem jp_pow {s : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677) (n : ℕ) :
    (0.495338848675:ℝ)^n ≤ s^n ∧ s^n ≤ (0.495338848677:ℝ)^n := by
  have hs0 : 0 < s := by linarith [hs.1]
  exact ⟨pow_le_pow_left₀ (by norm_num) hs.1.le n, pow_le_pow_left₀ hs0.le hs.2.le n⟩

theorem jp_R_bound {s R : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677)
    (he : (25*s^2)*R = 8-40*s+57*s^2) :
    0.35409 ≤ R ∧ R ≤ 0.35410 := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hd : 0 < 25*s^2 := by positivity
  constructor <;> apply (mul_le_mul_iff_right₀ hd).mp <;> linarith only [hs.1, hs.2, jp_pow hs 2, he]

theorem jp_h_bound {s h : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677)
    (he : (125*s-50)*h = -50+269*s-976*s^2+1806*s^3-1024*s^4) :
    0.13616 ≤ h ∧ h ≤ 0.13617 := by
  have hd : 0 < 125*s-50 := by linarith [hs.1]
  constructor <;> apply (mul_le_mul_iff_right₀ hd).mp <;>
    linarith only [hs.1, hs.2, jp_pow hs 2, jp_pow hs 3, jp_pow hs 4, he]

theorem jp_C_bound {s C : ℝ} (hs : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677)
    (he : (250*s^3-100*s^2)*C =
      64-800*s+4062*s^2-10987*s^3+16858*s^4-13368*s^5+4096*s^6) :
    0.99309 ≤ C ∧ C ≤ 0.99310 := by
  have hd : 0 < 250*s^3-100*s^2 := by linarith only [jp_pow hs 2, jp_pow hs 3]
  constructor <;> apply (mul_le_mul_iff_right₀ hd).mp <;>
    linarith only [hs.1, hs.2, jp_pow hs 2, jp_pow hs 3, jp_pow hs 4, jp_pow hs 5, jp_pow hs 6, he]

theorem params : ∃ s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677,
    let b := 1/(4*s)
    let t := 1-s
    let c := t*(1-b)
    let R := (s^2+b^2+c^2-m)/(s^2+b+t*c-m)
    let p := 2*(1-R)*s-2*t*(1-b)^2+2*R*t*(1-b)
    let r := 2*b-2*c*t-R*(1-t^2)
    let j := -2*(1-b)*b
    let k := 2*t*(1-2*b)
    let h := (b*r-s*p)/(s*j-b*k)
    let C := (p+h*j)/b
    Params s b R h C := by
  obtain ⟨s, hs, h0⟩ := jp_root
  refine ⟨s, hs, ?_⟩
  intro b t c R p r j k h C
  have hs0 : 0 < s := by linarith [hs.1]
  have hb : b = 1/(4*s) := rfl
  have hbb := jp_b hs hb
  have hb0 : 0 < b := by linarith [hbb.1]
  have hm : 4*s*b = 1 := by rw [hb]; field_simp
  have hD : 0 < s^2+b+t*c-m := by
    have ht : 0 ≤ t := by unfold t; linarith [hs.2]
    have hc : 0 ≤ c := mul_nonneg ht (by linarith [hbb.2])
    unfold m
    linarith only [hbb.1, sq_nonneg s, mul_nonneg ht hc]
  have hE : R*(s^2+b+t*c-m) = s^2+b^2+c^2-m := div_mul_cancel₀ _ hD.ne'
  have hR : R = 1-2*c*b/m := jp_R hs0 hb h0 hD rfl
  have hd : s*j-b*k ≠ 0 := jp_den hs hb
  have hh : h*(s*j-b*k) = b*r-s*p := div_mul_cancel₀ _ hd
  have hC : C*b = p+h*j := div_mul_cancel₀ _ hb0.ne'
  have hp := jp_h_poly hs0 hb hR hh
  have hq := jp_C_poly hs0 hb hR hp hC
  refine ⟨hs, hbb, jp_R_bound hs (jp_R_poly hs0 hb hR), jp_h_bound hs hp,
    jp_C_bound hs hq, hm, hR, jp_basic hm hR hE, ?_, ?_⟩
  · change p - 2*h*(1-b)*b = C*b
    rw [hC]
    unfold j
    ring
  · change r+h*k = C*s
    apply mul_right_cancel₀ hb0.ne'
    linear_combination -hh - s*hC

end
end Joint
