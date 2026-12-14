import Conjectures.Tfc.Tf081.GroundDefs

namespace TF081
noncomputable section
open Real Set TF082Q

def c1 (k e t : ℝ) := ea k e t*(2-e)/2
def c2 (k e t : ℝ) := eb k e t*(2+t*e)/2
def Phi (k e t x : ℝ) := c1 k e t*x^(1-e)+c2 k e t*x^(1+t*e)
def charge (k e t x : ℝ) := c1 k e t*(1-e)*x^(-e)+c2 k e t*(1+t*e)*x^(t*e)
def sec (k e t x y : ℝ) := if x=y then charge k e t x else (Phi k e t x-Phi k e t y)/(x-y)

lemma csum (k e : ℝ) {t : ℝ} (ht : 0<t) : c1 k e t + c2 k e t = 1 := by
  unfold c1 c2 ea eb
  field_simp
  ring

lemma sec_mul (k e t x y : ℝ) : sec k e t x y * (x-y) = Phi k e t x - Phi k e t y := by
  unfold sec
  split
  · subst y
    simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr ‹x ≠ y›)

lemma sec_comm (k e t x y : ℝ) : sec k e t x y = sec k e t y x := by
  by_cases h : x = y
  · rw [h]
  · simp only [sec, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]

lemma sec_meas (k e t : ℝ) : Measurable (fun z : ℝ × ℝ => sec k e t z.1 z.2) := by
  unfold sec charge Phi
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop)
    (by fun_prop)

lemma derivPhi (k e t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Phi k e t) (charge k e t x) x := by
  convert ((Real.hasDerivAt_rpow_const (p:=1-e) (Or.inl hx.ne')).const_mul (c1 k e t)).add
    ((Real.hasDerivAt_rpow_const (p:=1+t*e) (Or.inl hx.ne')).const_mul (c2 k e t)) using 1
  · rfl
  simp only [charge,show 1-e-1= -e by ring,show 1+t*e-1=t*e by ring]
  ring

private lemma sec_ordered (k e t : ℝ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ x ∈ Icc u v, sec k e t u v = charge k e t x := by
  have hc : ContinuousOn (Phi k e t) (Icc u v) :=
    fun _ h => (derivPhi k e t (hu.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (Phi k e t) (charge k e t) hv hc
    (fun _ hu' => derivPhi k e t (hu.trans hu'.1))
  exact ⟨x,Ioo_subset_Icc_self hx,by rw [sec_comm,sec,ite_eq_right hv.ne',h]⟩

lemma sec_mid (k e t : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ x ∈ Icc (min u v) (max u v), sec k e t u v = charge k e t x := by
  rcases lt_trichotomy u v with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact sec_ordered k e t hu h
  · subst v
    exact ⟨u,by simp,by simp [sec]⟩
  · rw [min_eq_right h.le,max_eq_left h.le,sec_comm]
    exact sec_ordered k e t hv h

end
end TF081
