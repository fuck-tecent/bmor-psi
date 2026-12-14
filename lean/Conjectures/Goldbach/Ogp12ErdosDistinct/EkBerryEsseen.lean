import Conjectures.Goldbach.Ogp12ErdosDistinct.EkModel
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkStein

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Finset
noncomputable section

def standard (s : ℝ) (n : ℕ) := ((n : ℝ)-s^2)/s
def below (b : ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ b then 1 else 0
def dyn (s t : ℝ) (n : ℕ) := s*(stein t (standard s n + 1/s)-stein t (standard s n)) -
  standard s n * stein t (standard s n)

variable {P : Finset ℕ} {w : ℕ → ℝ} {s H : ℝ}

lemma first_moment (hw : good P w) (hs : 1 ≤ s) (hm : |mu P w - s^2| ≤ s) :
    avg P w (fun n => |standard s n|) ≤ 4 := by
  have hs0 : 0 < s := by linarith
  have hb : avg P w (fun n => standard s n ^ 2) ≤ 3 := by
    have he (n : ℕ) : standard s n ^ 2 = (1/s^2)*(((n : ℝ)-mu P w)^2 +
        (2*(mu P w-s^2))*((n : ℝ)-mu P w) + (mu P w-s^2)^2) := by
      unfold standard; field_simp; ring
    simp_rw [he]
    rw [avg_mul,avg_add,avg_add,avg_mul,avg_sub,avg_mean,avg_const,avg_const,sub_self,
      mul_zero,add_zero,one_div,inv_mul_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at hh
    nlinarith [avg_variance hw, (abs_le.mp hm).2]
  have h : avg P w (fun n => |standard s n|) ≤ avg P w (fun n => standard s n ^ 2 + 1) :=
    avg_mono hw fun n => by nlinarith [sq_nonneg (|standard s n|-1),sq_abs (standard s n)]
  rw [avg_add,avg_const] at h
  exact h.trans (by linarith)

lemma dyn_bound (hw : good P w) (hs : 0 < s) (hm : |mu P w - s^2| ≤ H)
    (hv : squareSum P w ≤ H) (t : ℝ) : |avg P w (dyn s t)| ≤ 3*cap*H/s := by
  let F := fun n => stein t (standard s n)
  let G := fun n => F (n+1)
  have hf (n : ℕ) : |F n| ≤ cap := (stein_bounds ..).2
  have he (n : ℕ) : dyn s t n = (1/s)*(s^2 * G n - (n : ℝ)*F n) := by
    have hh : standard s n + 1/s = standard s (n+1) := by unfold standard; push_cast; ring
    rw [dyn,hh]; unfold G F standard; field_simp; ring
  have ha : |avg P w G| ≤ cap := avg_le hw fun n => hf (n+1)
  have hb : |avg P w (fun n => (n : ℝ)*F n) - mu P w * avg P w G| ≤ 2*cap*H :=
    (avg_bias hw hf).trans (mul_le_mul_of_nonneg_left hv (by have := cap_pos; positivity))
  have hc : |(mu P w - s^2)* avg P w G| ≤ H * cap := by
    rw [abs_mul]; exact mul_le_mul hm ha (abs_nonneg _) ((abs_nonneg _).trans hm)
  have he' : dyn s t = fun n => (1/s)*(s^2 * G n - (n : ℝ)*F n) := funext he
  rw [he',avg_mul,avg_sub,avg_mul,one_div,inv_mul_eq_div,abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith

lemma stein_sandwich (hw : good P w) (hs : 1 ≤ s) (hm : |mu P w - s^2| ≤ H)
    (hv : squareSum P w ≤ H) (hH : H ≤ s) (t : ℝ) :
    let E := (3*cap*H+cap+8)/s
    avg P w (fun n => cut t (standard s n+1/s)) - cdf t ≤ E ∧
    cdf t - avg P w (fun n => cut t (standard s n)) ≤ E := by
  intro E
  have hs0 : 0 < s := by linarith
  let R (n : ℕ) := (1/s)*(cap+2*|standard s n|)
  have hr : avg P w R ≤ (cap+8)/s := by
    unfold R
    rw [avg_mul,avg_add,avg_const,avg_mul,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [first_moment hw hs (hm.trans hH)]) hs0.le
  have hd := abs_le.mp (dyn_bound hw hs0 hm hv t)
  have hu : avg P w (fun n => cut t (standard s n + 1/s) - cdf t - R n) ≤ avg P w (dyn s t) :=
    avg_mono hw fun n => (stein_step t _ hs0).1
  have hl : avg P w (dyn s t) ≤ avg P w (fun n => cut t (standard s n) - cdf t + R n) :=
    avg_mono hw fun n => (stein_step t _ hs0).2
  rw [avg_sub,avg_sub,avg_const] at hu
  rw [avg_add,avg_sub,avg_const] at hl
  unfold E
  simp only [div_eq_mul_inv] at hr hd hu ⊢
  constructor <;> linarith

theorem bernoulli_normal (hw : good P w) (hs : 1 ≤ s) (hm : |mu P w - s^2| ≤ H)
    (hv : squareSum P w ≤ H) (hH : H ≤ s) (t : ℝ) :
    |avg P w (below (s^2+t*s)) - cdf t| ≤ (3*cap*H+cap+9)/s := by
  have hs0 : 0 < s := by linarith
  have he : below (s^2+t*s) = fun n => cut t (standard s n) := by
    ext n; unfold cut below standard
    simp only [div_le_iff₀ hs0,sub_le_iff_le_add']
  have hu := (stein_sandwich hw hs hm hv hH (t+1/s)).1
  simp only [cut, add_le_add_iff_right] at hu
  have hl := (stein_sandwich hw hs hm hv hH t).2
  have hc := cdf_shift (show t ≤ t+1/s by linarith [one_div_pos.mpr hs0])
  rw [he,abs_le]; unfold cut at hl ⊢
  simp only [div_eq_mul_inv] at hl hu hc ⊢
  constructor <;> linarith [inv_pos.mpr hs0]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
