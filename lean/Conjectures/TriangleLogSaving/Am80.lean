import Mathlib

section
open Filter Topology Finset
noncomputable section
namespace Cubic80
def w := Complex.exp (Complex.I*((2*Real.pi/3 : ℝ):ℂ))
def arg (a : ℂ) (u : ℝ) := Complex.I * ((u:ℂ) * a)
def poly (a : ℂ) (u : ℝ) := (1 + arg a u) + (arg a u)^2/2
def wave (a : ℂ) (u : ℝ) := (Real.cos ((u:ℂ) * a).re : ℂ)^2 * Complex.exp (arg a u)
def total (u : ℝ) := ∑ j ∈ range 3, wave (w^j) u
lemma w_cube : w ^ 3 = 1 := by
  unfold w
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring
lemma w_re : w.re = -1/2 := by
  unfold w
  rw [mul_comm,Complex.exp_ofReal_mul_I_re, show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring
lemma w_sq : w ^ 2 = -1 - w := by
  have h : w ≠ 1 := by
    intro h
    have := w_re
    rw [h,Complex.one_re] at this
    norm_num at this
  have h0 : (w-1)*(w^2-(-1-w)) = 0 := by
    linear_combination w_cube
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h))

lemma rem (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (fun u : ℝ => (poly a u - Complex.exp (arg a u))/(u:ℂ)^2)
      (𝓝[>] 0) (𝓝 (0:ℂ)) := by
  have h : Tendsto (fun u : ℝ => u * (4/18:ℝ)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul_const (4/18:ℝ)
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu h1
  change 0 < u at hu
  have hn : ‖arg a u‖ = u := by
    simp [arg,ha,Real.norm_eq_abs,abs_of_pos hu]
  have he := Complex.exp_bound (x := arg a u) (by rw [hn];exact le_of_lt h1) (n:=3) (by norm_num)
  rw [hn] at he
  norm_num [sum_range_succ,Nat.factorial] at he
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,norm_sub_rev]
  rw [div_le_iff₀ (by positivity)]
  unfold poly
  exact he.trans (by right;ring)

lemma lim (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (fun u : ℝ => (poly a u - wave a u)/(u:ℂ)^2)
      (𝓝[>] 0) (𝓝 ((a.re:ℂ)^2)) := by
  have h : Continuous (fun u : ℝ =>
      ((Real.sinc (u*a.re):ℂ) * (a.re:ℂ))^2 * Complex.exp (arg a u)) := by
    unfold arg
    fun_prop
  have hh := (rem a ha).add (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  simp only [arg,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
      Real.sinc_zero,Complex.ofReal_one,one_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have eq : ((Real.cos (u*a.re):ℂ)^2 + ((u:ℂ) * ((Real.sinc (u*a.re):ℂ) * a.re))^2) = 1 := by
    have eq0 : u * (Real.sinc (u*a.re) * a.re) = Real.sin (u*a.re) := by
      rw [← mul_assoc,mul_comm u,mul_assoc]
      by_cases hv : u*a.re = 0
      · simp [hv]
      simp [Real.sinc,hv]
    exact_mod_cast (show (Real.cos (u*a.re))^2+(u * (Real.sinc (u*a.re) * a.re))^2=1 by
      rw [eq0,Real.cos_sq_add_sin_sq])
  simp only [wave,arg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hz : (u:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hu
  field_simp [hz]
  linear_combination (norm := ring_nf) Complex.exp (Complex.I * ((u:ℂ)*a)) * eq

end Cubic80
end
open Filter Topology Finset
noncomputable section
namespace Cubic80
lemma all_poly (u : ℝ) : ∑ j ∈ range 3, poly (w^j) u = 3 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,w_sq,poly,arg]
  linear_combination (Complex.I*(u:ℂ))^2 * w_sq
lemma all_re : ∑ j ∈ range 3, ((w^j).re:ℂ)^2 = 3/2 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,w_sq,Complex.sub_re,
    Complex.neg_re,Complex.one_re,w_re]
  norm_num
lemma all_lim : Tendsto (fun u : ℝ => (3-total u)/(u:ℂ)^2)
      (𝓝[>] 0) (𝓝 (3/2:ℂ)) := by
  have h : ‖w‖ = 1 := by simp [w,Complex.norm_exp]
  rw [← all_re]
  have hl := tendsto_finsetSum (range 3) (fun j _ => lim (w^j) (by rw [norm_pow,h,one_pow]))
  apply hl.congr'
  filter_upwards with u
  simp only [total,← sum_div,sum_sub_distrib,all_poly]
lemma no_cubic (C δ : ℝ) (hC : 0 < C) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u < δ ∧ C*u^3 < ‖total u-total 0‖ := by
  have h : (1:ℝ) < ‖(3/2:ℂ)‖ := by norm_num [norm_div]
  have h₀ : total 0 = 3 := by norm_num [total,wave,arg,sum_range_succ]
  have hh : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 1 < ‖(3-total u)/(u:ℂ)^2‖ :=
    all_lim.norm.eventually (lt_mem_nhds h)
  have hu' : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,h1,hu,hd',hc⟩ := (hh.and (hu'.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)).and
     (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (one_div_pos.mpr hC)))))).exists
  change 0 < u at hu
  refine ⟨u,hu,hd',?_⟩
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,lt_div_iff₀ (by positivity)] at h1
  rw [h₀,norm_sub_rev]
  exact lt_trans (by convert mul_lt_mul_of_pos_right ((lt_div_iff₀' hC).mp hc) (sq_pos_of_pos hu) using 1;ring) h1
end Cubic80
end
end

theorem Conjectures.TriangleLogSaving.Am80 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let ω := e (2*Real.pi/3)
let W := fun u : ℝ => ∑ j ∈ Finset.range 3,
 let z := (u:ℂ)*ω^j
 (Real.cos z.re ^ 2:ℂ)*Complex.exp (Complex.I*z)
(∀ u : ℝ, ∀ j ∈ Finset.range 3, ((u:ℂ)*ω^j)^3 = (u:ℂ)^3) ∧
Filter.Tendsto (fun u : ℝ => (3-W u)/(u:ℂ)^2)
 (nhdsWithin 0 (Set.Ioi 0)) (nhds (3/2:ℂ)) ∧
∀ C δ : ℝ, 0 < C → 0 < δ → ∃ u : ℝ, 0 < u ∧ u < δ ∧ C*u^3 < ‖W u-W 0‖
) := by
  refine ⟨?_, Cubic80.all_lim, Cubic80.no_cubic⟩
  intro u j _
  change ((u:ℂ)*Cubic80.w^j)^3 = (u:ℂ)^3
  rw [mul_pow,← pow_mul,mul_comm j,pow_mul,Cubic80.w_cube,one_pow,mul_one]
