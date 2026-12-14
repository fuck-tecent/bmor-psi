import Conjectures.Tfc.Tf081.MomentData

open MeasureTheory Real Filter Topology
namespace TF081
noncomputable section

def rootRad (s : ℝ) := Real.sqrt (4*Real.pi)*exp (3/2*s)
theorem rootSq (s : ℝ) : (rootRad s)^2 = rad s := by
  rw [rootRad,mul_pow,sq_sqrt (by positivity),← Real.exp_nat_mul,rad,← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma bridge (b : Bool) {x y : ℝ → ℝ} {s k e t δ h : ℝ}
    (hx : 0<x s) (hy : 0<y s)
    (hh : h=exp (k*e^2*s/2)*(rootRad s*(x s-y s))/δ) :
    ∃ z ∈ Set.Icc (min (x s) (y s)) (max (x s) (y s)),
      DD b e t δ x y s = rootRad s * exp (-(k*e^2)*s/2)*grad b e t z*h := by
  obtain ⟨z,hz,heq⟩ := gradMiddle b e t hx hy
  refine ⟨z,hz,?_⟩
  rw [DD,←mul_sub,heq,←rootSq,hh]
  have hf : exp (-(k*e^2)*s/2)*exp (k*e^2*s/2) = 1 := by
    rw [←exp_add,show -(k*e^2)*s/2+k*e^2*s/2=0 by ring,exp_zero]
  linear_combination -(rootRad s^2*grad b e t z*(x s-y s)/δ)*hf

lemma fee_nonneg {e t x : ℝ} (he : 0<e) (ht : 0<t) (ht' : t≤1) (hx : 0<x) :
    0 ≤ fee e t x :=
  le_trans (by positivity) (feeControl he ht ht' hx).1

theorem bridge_bound (b : Bool) {x y : ℝ → ℝ} {s k e t δ h : ℝ}
    (hk : 1/2≤k) (hk' : k≤2) (ht : 0<t) (ht' : t≤1/100) (he : 0<e) (he' : e ≤ t/256)
    (hx : 0<x s) (hy : 0<y s) (hs : s ≤ -2/3*log (max (x s) (y s)) + 1)
    (hh : h=exp (k*e^2*s/2)*(rootRad s*(x s-y s))/δ) (ε : ℝ) :
    0 ≤ DU e t x y s*ε^2 + DD b e t δ x y s*ε + DV k e t h s (x s) (y s) := by
  have hr : 0 ≤ rad s := by unfold rad; positivity
  have fa := fee_nonneg he ht (by linarith only [ht']) hx
  have fb := fee_nonneg he ht (by linarith only [ht']) hy
  have fp : fee e t (max (x s) (y s)) ≤ fee e t (x s)+fee e t (y s) := by
    rcases le_total (x s) (y s) with hh'|hh'
    · rw [max_eq_right hh']; exact le_add_of_nonneg_left fa
    · rw [max_eq_left hh']; exact le_add_of_nonneg_right fb
  obtain ⟨z,hz,eq⟩ := bridge b hx hy hh
  let a := (max (x s) (y s))^(-e)+(max (x s) (y s))^(t*e)
  have ha : 0≤a := by unfold a; positivity
  have hb := gradBound b he (by linarith only [he',ht']) ht (by linarith only [ht'])
    ((lt_min hx hy).trans_le hz.1) hz.2
  have h1 : rad s*(grad b e t z)^2 ≤ DU e t x y s*a := by
    unfold DU
    linarith only [mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_right fp (mul_nonneg hr ha)]
  have h2 : exp (-(k*e^2)*s)*a*h^2 ≤ DV k e t h s (x s) (y s) := by
    apply le_trans (mul_le_mul_of_nonneg_right (momentPot hk hk' ht ht' he he' hx hy hs) (sq_nonneg h))
    unfold DV
    exact le_of_eq (by ring)
  have h3 : (DD b e t δ x y s)^2 ≤ DU e t x y s * DV k e t h s (x s) (y s) := by
    rw [eq,mul_pow,mul_pow,mul_pow,rootSq,← Real.exp_nat_mul,
      show ((2:ℕ):ℝ)*(-(k*e^2)*s/2)= -(k*e^2)*s by push_cast;ring]
    have hu : 0≤DU e t x y s := by unfold DU; positivity
    linarith only [mul_le_mul_of_nonneg_right h1
      (show 0≤exp (-(k*e^2)*s)*h^2 by positivity),mul_le_mul_of_nonneg_left h2 hu]
  have hu : 0≤DU e t x y s*ε^2 := by unfold DU; positivity
  have hv : 0≤DV k e t h s (x s) (y s) := le_trans (by positivity) h2
  by_contra! hn
  have h4 := pow_lt_pow_left₀ (show DU e t x y s*ε^2+
    DV k e t h s (x s) (y s) < -(DD b e t δ x y s * ε) by linarith only [hn]) (add_nonneg hu hv) (show (2:ℕ)≠0 by decide)
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)
  linarith only [h4,h5,mul_nonneg hu hv, hn,sq_nonneg (DU e t x y s*ε^2),
    sq_nonneg (DV k e t h s (x s) (y s))]

end
end TF081
