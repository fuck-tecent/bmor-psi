import Mathlib

noncomputable section
namespace AMTen
open Finset MeasureTheory

private lemma cos_approx (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1-x^2/2+x^4/24)| ≤ x^6/100 := by
  have hm : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound (hm.trans_le hx) (by decide : 0 < 6)
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,hm,
    show |x|^6=x^6 by rw [show 6=2*3 by rfl,pow_mul,sq_abs,pow_mul]] at hr
  have he : (∑ m ∈ range 6, ((x:ℂ)*Complex.I)^m/(m.factorial:ℂ)).re =
      1-x^2/2+x^4/24 := by
    norm_num [sum_range_succ,Nat.factorial,pow_succ,Complex.div_re,Complex.normSq_apply]
    ring
  rw [he] at hr
  norm_num [Nat.factorial] at hr
  linarith [show 0 ≤ x^6 by positivity]

private lemma moment (k : ℕ) (hk : 0 < k) :
    (∫ u in Set.Icc (0:ℝ) 1, Real.cos (k*Real.pi*u)) = 0 := by
  have hp : 0 < (k:ℝ)*Real.pi := mul_pos (by exact_mod_cast hk) Real.pi_pos
  have hf : Continuous (fun u => Real.cos (k*Real.pi*u)) := by fun_prop
  have h (x : ℝ) : HasDerivAt (fun u : ℝ => Real.sin (k*Real.pi*u)/(k*Real.pi))
      (Real.cos (k*Real.pi*x)) x := by
    simpa [hp.ne'] using (((hasDerivAt_id' x).const_mul (k*Real.pi)).sin.div_const (k*Real.pi))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hf.intervalIntegrable _ _)]
  simp [Real.sin_nat_mul_pi]

def wave (r u : ℝ) := Real.cos (r*Real.cos (2*Real.pi*u))
def J (r : ℝ) := ∫ u in Set.Icc (0:ℝ) 1, wave r u

private def quad (r u : ℝ) :=
  (1-r^2/4+r^4/64) + (-r^2/4+r^4/48) * Real.cos (4*Real.pi*u)
    + (r^4/192) * Real.cos (8*Real.pi*u)

private lemma quad_id (r u : ℝ) :
    quad r u = 1 - (r*Real.cos (2*Real.pi*u))^2/2 + (r*Real.cos (2*Real.pi*u))^4/24 := by
  unfold quad
  rw [show 8*Real.pi*u=2*(4*Real.pi*u) by ring,Real.cos_two_mul,
    show 4*Real.pi*u=2*(2*Real.pi*u) by ring,Real.cos_two_mul]
  ring

private lemma quad_int (r : ℝ) :
    (∫ u in Set.Icc (0:ℝ) 1, quad r u) = 1-r^2/4+r^4/64 := by
  have h4 := moment 4 (by decide)
  have h8 := moment 8 (by decide)
  norm_num at h4 h8
  have hi (k l : ℝ) : IntegrableOn (fun u => k * Real.cos (l*Real.pi*u)) (Set.Icc (0:ℝ) 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hc : IntegrableOn (fun _ => 1-r^2/4+r^4/64) (Set.Icc (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have hh : IntegrableOn (fun u => (1-r^2/4+r^4/64) + (-r^2/4+r^4/48) * Real.cos (4*Real.pi*u)) (Set.Icc (0:ℝ) 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  unfold quad
  rw [integral_add hh (hi _ _),integral_add hc (hi _ _),
    integral_const_mul,integral_const_mul,h4,h8,setIntegral_const,Real.volume_real_Icc_of_le zero_le_one]
  simp

private lemma J_close (r : ℝ) (hr : |r| ≤ 1) :
    |J r - (1-r^2/4+r^4/64)| ≤ r^6/100 := by
  have hw : Continuous (wave r) := by unfold wave; fun_prop
  have hq : Continuous (quad r) := by unfold quad; fun_prop
  rw [J, ← quad_int r,← integral_sub hw.integrableOn_Icc hq.integrableOn_Icc]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : IntegrableOn (fun u => |wave r u - quad r u|) (Set.Icc (0:ℝ) 1) :=
    (hw.sub hq).abs.integrableOn_Icc
  calc
    _ ≤ ∫ _u in Set.Icc (0:ℝ) 1, r^6/100 := by
      refine setIntegral_mono_on hi continuous_const.integrableOn_Icc measurableSet_Icc fun u _ => ?_
      have hru : |r*Real.cos (2*Real.pi*u)| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hp := pow_le_pow_left₀ (abs_nonneg _) hru 6
      rw [show 6=2*3 by rfl,pow_mul,pow_mul |r|,sq_abs,sq_abs,← pow_mul,← pow_mul] at hp
      rw [wave,quad_id]
      exact (cos_approx _ (hru.trans hr)).trans (div_le_div_of_nonneg_right hp (by norm_num))
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]; simp

private lemma log_bound (r : ℝ) (hr : |r| ≤ 1) :
    0 < J r ∧ |Real.log (J r) + r^2/4 + r^4/64| ≤ 3*r^6 := by
  let x := 1 - J r
  have h0 : 0 ≤ r^2 := sq_nonneg _
  have h1 : r^2 ≤ 1 := by nlinarith [sq_abs r,abs_nonneg r]
  have h2 : r^4 ≤ r^2 := by nlinarith
  have h3 : r^6 ≤ r^4 := by nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ r^4 by positivity)]
  have h6 : 0 ≤ r^6 := by positivity
  have herr : |x-r^2/4+r^4/64| ≤ r^6/100 := by
    rw [show x-r^2/4+r^4/64 = -(J r - (1-r^2/4+r^4/64)) by unfold x; ring,abs_neg]
    exact J_close r hr
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  have hx0 : 0 ≤ x := by linarith
  have hx : x ≤ r^2/2 := by linarith
  have hj : 1 - x = J r := by unfold x; ring
  refine ⟨by linarith,?_⟩
  have hl' := Real.abs_log_sub_add_sum_range_le (x:=x)
    (by rw [abs_of_nonneg hx0]; linarith) 2
  rw [abs_of_nonneg hx0,hj] at hl'
  norm_num [sum_range_succ] at hl'
  have hlog : |x + x^2/2 + Real.log (J r)| ≤ r^6 := by
    refine hl'.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith [pow_le_pow_left₀ hx0 hx 3,mul_le_mul_of_nonneg_left (show x ≤ 1/2 by linarith) h6]
  have hs : |x^2-(r^2/4)^2| ≤ r^6 := by
    rw [sq_sub_sq,abs_mul]
    have hm : |x-r^2/4| ≤ r^4 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hp : |x+r^2/4| ≤ r^2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact le_trans (mul_le_mul hp hm (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  have hlog' := abs_le.mp hlog
  have hs' := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem result (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    (∀ i, 0 < J (r i)) ∧
    |Real.log (∏ i, J (r i)) + (∑ i, (r i)^2)/4 + (∑ i, (r i)^4)/64| ≤
      3 * ∑ i, (r i)^6 := by
  have hp (i : Fin m) := log_bound (r i) (hr i)
  refine ⟨fun i => (hp i).1,?_⟩
  rw [Real.log_prod (fun i _ => (hp i).1.ne'),Finset.sum_div,Finset.sum_div,
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (hp i).2)

end AMTen
end

theorem Conjectures.TriangleLogSaving.Am10 : (
open MeasureTheory in
open scoped Classical in
let J := fun r : ℝ => ∫ u in Set.Icc (0:ℝ) 1, Real.cos (r*Real.cos (2*Real.pi*u))

∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Fin m → ℝ), (∀ i, |r i| ≤ 1) →
(∀ i, 0 < J (r i)) ∧
|Real.log (∏ i, J (r i)) + (∑ i, (r i)^2)/4 + (∑ i, (r i)^4)/64| ≤
  C * ∑ i, (r i)^6
) := by
  exact ⟨3,by norm_num,AMTen.result⟩

