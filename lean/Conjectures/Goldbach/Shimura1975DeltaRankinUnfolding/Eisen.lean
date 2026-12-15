import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Rows
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Split

noncomputable section
namespace DeltaRankin
open Complex DRMeasure MeasureTheory
open scoped UpperHalfPlane Real

def E (z s : ℂ) := (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2

lemma esum (z : ℍ) (u : ℝ) (hu : 0 < u) :
    HasSum (fun v => (1:ℂ) * Real.exp (-π * Q z (vec v) * u)) (↑(theta z u) : ℂ) := by
  simp only [one_mul]
  apply Complex.hasSum_ofReal.mpr
  have hv (v) : vec v ≠ 0 := by
    obtain ⟨r,n,b⟩ := v
    have h := vg r n b
    intro he
    simp [he] at h
  let f (w : ℤ × ℤ) := if w = 0 then 0 else gauss z u w
  have hf : Function.support f ⊆ Set.range vec := by
    intro w hw
    exact vsurj w (by intro he; simp [Function.mem_support, f,he] at hw)
  have hh : ∑' w, f w = theta z u := by
    unfold theta
    refine tsum_congr fun w => ?_
    change (if w = (0,0) then 0 else gauss z u w) = _
    split_ifs
    · rfl
    unfold gauss Q
    rw [UpperHalfPlane.coe_im]
    congr 1
    ring
  rw [← hh, ← vinj.tsum_eq hf]
  simp only [f, if_neg (hv _)]
  exact ((gsum z hu).comp_injective vinj).hasSum

lemma epow (z : ℍ) (r : CosetIdx) (n : ℕ) (b : Bool) (s : ℂ) :
    1 / (Q z (vec (r,n,b)) : ℂ)^s =
    ((r.out⁻¹ • z).im:ℂ)^s * (1/((n:ℂ)+1)^(2*s)) := by
  rw [vQ,ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity),one_div,inv_div,
    ofReal_pow,ofReal_add,ofReal_natCast,ofReal_one]
  have he : (((n:ℂ)+1)^2)^s = ((n:ℂ)+1)^(2*s) := by
    simpa using (natCast_cpow_natCast_mul (n+1) 2 s).symm
  rw [he, div_eq_mul_one_div]

def K (s : ℂ) := s*(s-1)*(π:ℂ)^(-s)*Gamma s * riemannZeta (2*s)

lemma eisen (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    E z s = K s * ∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s := by
  let p := Q z ∘ vec
  have hp (v) : 0 < p v := by
    rcases v with ⟨r,n,b⟩
    simp only [p,Function.comp_apply,vQ]
    positivity
  have hu : Summable (fun v => 1/(p v)^s.re) := (qsum z hs).comp_injective vinj
  have hm := mellinPi (p := p) (a := fun _ => 1) (s := s) (F := fun u => ↑(theta z u))
    (fun v => Or.inr (hp v)) (by linarith) (esum z) (by simpa using hu)
  have hsplit := splitM _ hs hm.1 (fun _ h => inversion z h)
  let f := fun v => 1/(p v : ℂ)^s
  have hf : Summable f := by
    refine Summable.of_norm (hu.congr fun v => ?_)
    rw [show f v = _ from rfl, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (hp v)]
  have hz : 1 < (2*s).re := by simp; linarith
  have hr (r : CosetIdx) :
      ∑' v : ℕ × Bool, f (r,v) = (2*riemannZeta (2*s)) * ((r.out⁻¹ • z).im:ℂ)^s := by
    rw [(hf.prod_factor r).tsum_prod, zeta_eq_tsum_one_div_nat_add_one_cpow hz, ← tsum_mul_left,
      ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype,Fintype.sum_bool]
    simp only [f,p,Function.comp_apply,epow]
    ring
  have htot : ∑' v, f v = (2*riemannZeta (2*s)) * ∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s := by
    rw [hf.tsum_prod,← tsum_mul_left]
    exact tsum_congr hr
  rw [hm.2, htot] at hsplit
  unfold E K
  rw [hsplit]
  ring
