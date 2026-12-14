import Conjectures.Tfc.Tf081.MomentGrad
import Conjectures.Tfc.Tf081.MomentPot

open MeasureTheory Real
namespace TF081
noncomputable section

def rad (s : ℝ) := 4*Real.pi*Real.exp s^3

def MM (e t C : ℝ) (x : ℝ → ℝ) := (∀ s, 0<x s) ∧
    (∫ s,rad s*(x s)^(2-e))=1 ∧ (∫ s,rad s*(x s)^(2+t*e))=1 ∧
    1-C*t*e^2 ≤ (∫ s,rad s*(x s)^2) ∧ Integrable (fun s=>rad s*(x s)^2) volume

def DU (e t : ℝ) (x y : ℝ → ℝ) (s : ℝ) :=
  400*(rad s*fee e t (x s) + rad s*fee e t (y s))
def DV (k e t h s x y : ℝ) :=
  16*((1+50*t)*(exp (-(k*e^2)*s)*sec k e t x y*h^2)-h^2)/t
def DD (b : Bool) (e t δ : ℝ) (x y : ℝ → ℝ) (s : ℝ) :=
  (rad s*primitive b e t (x s) - rad s*primitive b e t (y s))/δ

theorem MM.low {e t C : ℝ} {x : ℝ → ℝ} (h : MM e t C x) :
    Integrable (fun s => rad s*(x s)^(2-e)) volume :=
  by by_contra hn; exact zero_ne_one ((integral_undef hn).symm.trans h.2.1)
theorem MM.high {e t C : ℝ} {x : ℝ → ℝ} (h : MM e t C x) :
    Integrable (fun s => rad s*(x s)^(2+t*e)) volume :=
  by by_contra hn; exact zero_ne_one ((integral_undef hn).symm.trans h.2.2.1)

set_option maxHeartbeats 800000 in
theorem MM.fee_int {e t C : ℝ} {x : ℝ → ℝ} (h : MM e t C x)
    (he : 0<e) (ht : 0<t) (ht' : t ≤ 1) (hc : 0 ≤ C) :
    Integrable (fun s => rad s*fee e t (x s)) volume ∧
    (∫ s,rad s*fee e t (x s)) ≤ 2+2*C := by
  have h1 := h.low
  have h2 := h.high
  have h3 := h.2.2.2.2
  have heq : (fun s => rad s*fee e t (x s)) =
      fun s => (rad s*(x s)^(2-e)+rad s*(x s)^(2+t*e)) +
        (t*(rad s*(x s)^(2-e))+rad s*(x s)^(2+t*e)-(1+t)*(rad s*(x s)^2))/(t*e^2) := by
    funext s
    unfold fee
    ring
  rw [heq]
  have ha := (h1.const_mul t).add h2
  have hb := (ha.sub (h3.const_mul (1+t))).div_const (t*e^2)
  refine ⟨(h1.add h2).add hb,?_⟩
  have hp := h1.add h2
  simp only [Pi.add_def, Pi.sub_def] at ha hb hp
  rw [integral_add hp hb, integral_add h1 h2,integral_div,
    integral_sub ha (h3.const_mul (1+t)),integral_add (h1.const_mul t) h2,
    integral_const_mul,integral_const_mul,h.2.1,h.2.2.1]
  rw [show (1:ℝ)+1=2 by norm_num,add_le_add_iff_left,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h.2.2.2.1 (show 0≤1+t by positivity),
    mul_le_mul_of_nonneg_right ht' (show 0≤C*t*e^2 by positivity)]

theorem MM.prim_int (b : Bool) {e t C : ℝ} {x : ℝ → ℝ} (h : MM e t C x) :
    Integrable (fun s => rad s*primitive b e t (x s)) volume ∧
    (∫ s,rad s*primitive b e t (x s)) = if b then 0 else 1 := by
  cases b
  · exact ⟨h.low,h.2.1⟩
  · simp only [primitive,ite_true,mul_div_assoc',mul_sub]
    exact ⟨(h.high.sub h.low).div_const _,by
      rw [integral_div,integral_sub h.high h.low,h.2.1,h.2.2.1,sub_self,zero_div]⟩

theorem DD_int (b : Bool) {e t C : ℝ} {x y : ℝ → ℝ} (hx : MM e t C x) (hy : MM e t C y) (δ : ℝ) :
    Integrable (DD b e t δ x y) volume ∧ (∫ s,DD b e t δ x y s)=0 := by
  obtain ⟨h1,h2⟩ := hx.prim_int b
  obtain ⟨h3,h4⟩ := hy.prim_int b
  refine ⟨(h1.sub h3).div_const _,?_⟩
  unfold DD
  rw [integral_div,integral_sub h1 h3,h2,h4,sub_self,zero_div]

end
end TF081
