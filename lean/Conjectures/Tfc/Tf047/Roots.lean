import Conjectures.Tfc.Tf047.RootsBase

/- Equal-area factorization from 001-actual-loglayer-t0 §7.
   At the coincident root a one-sided comparison gives the merger bound. -/
open Real Filter Topology
namespace TF47
noncomputable section

private lemma merge {A : ℝ}
    (h : ∀ v : ℝ, 0 ≤ v → prim v-prim (1/4)-law (1/4)*(v-1/4) ≥ A*(v-1/4)^2/2) :
    A ≤ 3/4 := by
  let Q := fun z : ℝ => (3/8-A/2)*(1+z)^2+z^2*(1/4+z/2+z^2/6)
  have hc : Continuous Q := by unfold Q; fun_prop
  have hq : 0 ≤ Q 0 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    have h0 : 0 ≤ (1/2:ℝ) := by norm_num
    have h1 := h ((1/2+z)^2) (sq_nonneg _)
    rw [show (1:ℝ)/4 = (1/2)^2 by norm_num,prim_sq h0,law_sq h0,prim_sq (by linarith : 0 ≤ 1/2+z)] at h1
    apply nonneg_of_mul_nonneg_right _ (pow_pos hz' 2)
    unfold Q
    linarith only [h1]
  unfold Q at hq
  norm_num at hq
  linarith

private lemma splitRoots {x y A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y < x)
    (he : law (x^2)-A*x^2 = law (y^2)-A*y^2)
    (heq : 2*(prim (x^2)-prim (y^2)) = (law (x^2)+law (y^2))*(x^2-y^2)) :
    x+y=1 ∧ (x-y)^2=4*A-3 := by
  rw [prim_sq hx,prim_sq hy,law_sq hx,law_sq hy] at heq
  have e : (x-y)^3*(1-(x+y)^3) = 0 := by linarith only [heq]
  have hs := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (sub_pos.mpr h).ne')
  have ht : (1-(x+y))*(1+(x+y)+(x+y)^2) = 0 := by linarith only [hs]
  have hp : 0 < 1+(x+y)+(x+y)^2 := by positivity
  have hs' : x+y=1 := by linarith only [(mul_eq_zero.mp ht).resolve_right hp.ne']
  refine ⟨hs',?_⟩
  rw [law_sq hx,law_sq hy] at he
  have hq : (x-y)*((x-y)^2-(4*A-3)) = 0 := by
    rw [show y=1-x by linarith only [hs']] at he ⊢
    linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (sub_pos.mpr h).ne')

theorem roots {t a d : ℝ} (ha : 1/4 ≤ a) (hd : d ≤ 1/4) (hd0 : 0 ≤ d)
    (he : law a-Real.exp (-t)*a = law d-Real.exp (-t)*d)
    (ua : ∀ v : ℝ, 0 ≤ v → prim v-prim a-law a*(v-a) ≥ Real.exp (-t)*(v-a)^2/2)
    (ud : ∀ v : ℝ, 0 ≤ v → prim v-prim d-law d*(v-d) ≥ Real.exp (-t)*(v-d)^2/2) :
    a = pin t ∧ d = pout t := by
  rw [pin_eq,pout_eq]
  rcases (hd.trans ha).eq_or_lt with h|h
  · have h0 : a=1/4 := by linarith
    rw [h0] at ua
    have hm := merge ua
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 4*Real.exp (-t)-3 ≤ 0),h,h0]
    norm_num
  have ha0 := hd0.trans h.le
  have heq : 2*(prim a-prim d) = (law a+law d)*(a-d) := by
    have h1 := congrArg (fun x => x*(a-d)) he
    linarith only [ua d hd0,ud a ha0,h1]
  have hxy := Real.sqrt_lt_sqrt hd0 h
  obtain ⟨hs,hf⟩ := splitRoots (A := Real.exp (-t)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hxy
    (by rwa [Real.sq_sqrt hd0,Real.sq_sqrt ha0])
    (by rwa [Real.sq_sqrt hd0,Real.sq_sqrt ha0])
  rw [← hf,Real.sqrt_sq (sub_nonneg.mpr hxy.le)]
  rw [show (1+(√a-√d))/2 = √a by linarith,show (1-(√a-√d))/2 = √d by linarith]
  rw [Real.sq_sqrt ha0,Real.sq_sqrt hd0]
  exact ⟨rfl,rfl⟩

end
end TF47
