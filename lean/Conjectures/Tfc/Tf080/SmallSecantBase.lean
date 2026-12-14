import Mathlib

/- The diagonal agrees with the derivative charge of
Tf086SmoothTests.Potential (mili-ux, Apache-2.0). -/
namespace TF085
noncomputable section
open Real Set Filter
open scoped Topology

def Φ (A τ x : ℝ) := x*(A - (2/3)*Real.log x + τ/2*((Real.log x)^2+Real.log x))

def slopeCharge (A τ u : ℝ) :=
  A - (2/3)*(Real.log u+1) + (τ/2)*((Real.log u)^2 + 3*Real.log u+1)

def sec (A τ u v : ℝ) := if u=v then slopeCharge A τ u else (Φ A τ u - Φ A τ v)/(u-v)

lemma sec_mul (A τ u v : ℝ) : sec A τ u v * (u-v) = Φ A τ u - Φ A τ v := by
  unfold sec
  split
  · subst v
    simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr ‹u ≠ v›)

lemma sec_comm (A τ u v : ℝ) : sec A τ u v = sec A τ v u := by
  by_cases h : u = v
  · rw [h]
  · simp only [sec, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]

lemma sec_meas (A τ : ℝ) : Measurable (fun z : ℝ × ℝ => sec A τ z.1 z.2) := by
  unfold sec slopeCharge Φ
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop)
    (by fun_prop)

lemma derivPhi (A τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Φ A τ) (slopeCharge A τ x) x := by
  have l := Real.hasDerivAt_log hx.ne'
  convert (hasDerivAt_id' x).mul (((hasDerivAt_const x A).sub (l.const_mul (2/3))).add
    (((l.pow 2).add l).const_mul (τ/2))) using 1
  · rfl
  simp only [slopeCharge, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

private lemma sec_ordered (A τ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ x ∈ Icc u v, sec A τ u v = slopeCharge A τ x := by
  have hc : ContinuousOn (Φ A τ) (Icc u v) :=
    fun _ h => (derivPhi A τ (hu.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (Φ A τ) (slopeCharge A τ) hv hc
    (fun _ h => derivPhi A τ (hu.trans h.1))
  exact ⟨x,Ioo_subset_Icc_self hx,by rw [sec_comm,sec,ite_eq_right hv.ne',e]⟩

lemma sec_mid (A τ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ x ∈ Icc (min u v) (max u v), sec A τ u v = slopeCharge A τ x := by
  rcases lt_trichotomy u v with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact sec_ordered A τ hu h
  · subst v
    exact ⟨u,by simp,by simp [sec]⟩
  · rw [min_eq_right h.le,max_eq_left h.le,sec_comm]
    exact sec_ordered A τ hv h

end
end TF085
