import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set intervalIntegral Filter

set_option maxHeartbeats 1500000 in
private theorem integratedPhase : (∀ (x y ε : ℝ),
  let u : ℝ := ε * Real.cos ((x - y) / 2)
  let J2 : ℝ := ∑' k : ℕ, ((-1 : ℝ) ^ k) * (u ^ (2 * k + 2)) / (((Nat.factorial k * Nat.factorial (k + 2)) : ℕ) : ℝ)
  (1 / (2 * (Real.pi : ℂ))) *
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x + y + ε * (Real.sin (x - φ) + Real.sin (y - φ)) - 2 * φ : ℝ) : ℂ)))
    = ((J2 : ℝ) : ℂ)) := by
  intro x y ε u J
  let p := 2*Real.pi
  have pp : 0 < p := by unfold p;positivity
  have series (A Z : ℝ → ℂ) (c : ℂ) (a : Continuous A) (z : Continuous Z)
      (nz : ∀ t, ‖Z t‖ = 1) :
      (∫ t in (0:ℝ)..p, A t * Complex.exp (c*Z t)) =
        ∑' n : ℕ, (c^n/n.factorial) * (∫ t in (0:ℝ)..p, A t * Z t ^ n) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s:=Icc (0:ℝ) p) a.continuousOn
    let B (n : ℕ) (_ : ℝ) := ‖c‖^n / (n.factorial:ℝ) * M
    let F (n : ℕ) (t : ℝ) := (c^n/n.factorial) * (A t * Z t ^ n)
    simp_rw [← intervalIntegral.integral_const_mul]
    symm
    apply HasSum.tsum_eq
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F:=F) B
    · intro n
      exact (show Continuous (F n) by unfold F;fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with t ht
      rw [uIoc_of_le pp.le] at ht
      simp only [F,B,norm_mul,norm_div,norm_pow,nz,one_pow,mul_one,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hM t (Ioc_subset_Icc_self ht)) (by positivity)
    · filter_upwards with t _
      exact (NormedSpace.expSeries_div_hasSum_exp ‖c‖).summable.mul_right M
    · unfold B
      exact intervalIntegrable_const
    · filter_upwards with t _
      rw [Complex.exp_eq_exp_ℂ]
      apply ((NormedSpace.expSeries_div_hasSum_exp (c*Z t)).mul_left (A t)).congr_fun
      intro n
      unfold F
      rw [mul_pow]
      ring
  let m := (x+y)/2
  let Z (t : ℝ) := Complex.exp (Complex.I * ((m-t:ℝ):ℂ))
  let Y (t : ℝ) := Complex.exp (-(Complex.I * ((m-t:ℝ):ℂ)))
  have z : Continuous Z := by unfold Z;fun_prop
  have w : Continuous Y := by unfold Y;fun_prop
  have nz (t) : ‖Z t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have ny (t) : ‖Y t‖ = 1 := by unfold Y;rw [Complex.exp_neg,norm_inv];rw [Complex.norm_exp_I_mul_ofReal,inv_one]
  have orth (k n : ℕ) :
      (∫ t in (0:ℝ)..p, Z t ^ 2 * Z t ^ k * Y t ^ n) =
        if n = k+2 then (p:ℂ) else 0 := by
    let a : ℂ := ((n:ℂ)-k-2)*Complex.I
    let E (t : ℝ) := Complex.exp (a*((t:ℂ)-m))
    have eq (t) : Z t ^ 2 * Z t ^ k * Y t ^ n = E t := by
      unfold E a Z Y
      simp only [← Complex.exp_nat_mul,← Complex.exp_add, Complex.ofReal_sub]
      push_cast
      ring_nf
    simp_rw [eq]
    split
    · rename_i h
      have az : a = 0 := by unfold a;rw [h];push_cast;ring
      simp [E,az]
    · rename_i h
      have an : a ≠ 0 := by
        apply mul_ne_zero _ Complex.I_ne_zero
        intro e
        exact h (by exact_mod_cast (show (n:ℂ) = k+2 by calc
          _ = ((n:ℂ)-k-2)+k+2 := by ring
          _ = _ := by rw [e];ring))
      have der (t : ℝ) : HasDerivAt (fun s => E s / a) (E t) t := by
        have d : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by simpa using! (Complex.ofRealCLM.hasDerivAt (x:=t))
        have q := (((d.sub_const (m:ℂ)).const_mul a).cexp).div_const a
        unfold E
        convert q using 1
        simp
        <;> field_simp
      have ep : E p = E 0 := by
        have e := Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-k-2)
        push_cast at e
        unfold E
        rw [show a*((p:ℂ)-m) = ((n:ℂ)-k-2)*(2*Real.pi*Complex.I)+a*((0:ℝ)-m) by
          unfold a p;push_cast;ring,Complex.exp_add,e,one_mul]
      rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t)
        (Continuous.intervalIntegrable (by unfold E;fun_prop) _ _),ep,sub_self]
  have phase (t : ℝ) :
      Complex.exp (Complex.I*((x+y+ε*(Real.sin (x-t)+Real.sin (y-t))-2*t:ℝ):ℂ)) =
      Z t ^ 2 * Complex.exp (-(u:ℂ)*Y t) * Complex.exp ((u:ℂ)*Z t) := by
    have id : x+y+ε*(Real.sin (x-t)+Real.sin (y-t))-2*t =
        2*(m-t)+2*u*Real.sin (m-t) := by
      rw [Real.sin_add_sin,show (x-t+(y-t))/2=m-t by unfold m;ring,sub_sub_sub_cancel_right]
      unfold u m
      ring
    have sub : Z t - Y t = 2*((Real.sin (m-t):ℝ):ℂ)*Complex.I := by
      unfold Z Y
      rw [mul_comm Complex.I,← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,
        Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
      ring
    rw [id,show Z t^2 = Complex.exp (2*(Complex.I*((m-t:ℝ):ℂ))) by
      unfold Z;rw [two_mul,Complex.exp_add,pow_two],← Complex.exp_add,← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [show Z t = 2*((Real.sin (m-t):ℝ):ℂ)*Complex.I + Y t from sub_eq_iff_eq_add.mp sub]
    ring
  simp_rw [phase]
  rw [series (fun t => Z t^2 * Complex.exp (-(u:ℂ)*Y t)) Z u (by fun_prop) z nz]
  unfold J
  rw [Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro k
  have inner : (∫ t in (0:ℝ)..p, Z t^2 * Complex.exp (-(u:ℂ)*Y t) * Z t^k) =
      (-(u:ℂ))^(k+2)/(k+2).factorial * (p:ℂ) := by
    simp_rw [mul_right_comm (Z _ ^2) (Complex.exp _) (Z _ ^k)]
    rw [series (fun t => Z t^2 * Z t^k) Y (-(u:ℂ)) (by fun_prop) w ny]
    simp_rw [orth]
    rw [tsum_eq_single (k+2)]
    · simp
    · intro n hn
      simp [hn]
  rw [inner]
  unfold p
  push_cast
  rw [show -(u:ℂ) = (-1)*(u:ℂ) by ring,mul_pow,pow_add (-1:ℂ) k 2,
    pow_add (u:ℂ) k 2,pow_add (u:ℂ) (2*k) 2,mul_comm 2 k,pow_mul]
  have hn : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  <;> ring

open Finset
set_option maxHeartbeats 1500000 in
private theorem besselSmall : (∀ (u : ℝ), |u| ≤ 1 / 10 →
  let J2 : ℝ := ∑' k : ℕ, ((-1 : ℝ) ^ k) * (u ^ (2 * k + 2)) / (((Nat.factorial k * Nat.factorial (k + 2)) : ℕ) : ℝ)
  |J2 - u ^ 2 / 2| ≤ u ^ 4 / 6 ∧
  u ^ 2 / 3 ≤ J2 ∧ J2 ≤ u ^ 2 / 2) := by
  intro u hu J
  have h : u ^ 2 ≤ 1/100 := by nlinarith [sq_abs u, abs_nonneg u]
  have h1 : u ^ 2 < 1 := by linarith
  let f := fun k : ℕ => (u ^ 2) ^ (k+1) / ((k.factorial * (k+2).factorial : ℕ) : ℝ)
  have fn (k) : 0 ≤ f k := by unfold f;positivity
  have sf : Summable f := by
    apply Summable.of_nonneg_of_le fn _ (summable_geometric_of_lt_one (sq_nonneg u) h1)
    intro k
    apply le_trans (div_le_self (by positivity : 0 ≤ (u^2)^(k+1))
      (show 1 ≤ ((k.factorial * (k+2).factorial : ℕ) : ℝ) by
        exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))))
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) h1.le
  have af : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    unfold f
    apply div_le_div₀ (by positivity) _ (by positivity)
    · exact_mod_cast Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))
    · rw [pow_succ (u^2) (n+1)]
      exact mul_le_of_le_one_right (by positivity) h1.le
  have eq : J = ∑' i : ℕ, (-1)^i * f i := by
    apply tsum_congr
    intro i
    unfold f
    rw [← pow_mul, Nat.mul_add, ← mul_div_assoc]
  rw [eq]
  have lo := af.alternating_series_le_tendsto sf.tendsto_alternating_series_tsum 1
  have hi := af.tendsto_le_alternating_series sf.tendsto_alternating_series_tsum 0
  have f0 : f 0 = u^2 / 2 := by norm_num [f,Nat.factorial]
  have f1 : f 1 = u^4 / 6 := by norm_num [f,Nat.factorial]; ring
  norm_num [sum_range_succ,f0,f1] at lo hi
  have h4 : u^4 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_right h1.le (sq_nonneg u)]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_⟩ <;> linarith [sq_nonneg (u^2)]


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.R104 : ((∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ l : Fin n, 0 ≤ w l) →
    (∑ l : Fin n, ∑ m : Fin n, w l * w m * (Real.cos ((x l - x m) / 2)) ^ 2)
      = (1 / 2 : ℝ) * ((∑ l : Fin n, w l) ^ 2 +
          ‖∑ l : Fin n, ((w l : ℝ) : ℂ) * Complex.exp (Complex.I * ((x l : ℝ) : ℂ))‖ ^ 2) ∧
    (1 / 2 : ℝ) * (∑ l : Fin n, w l) ^ 2
      ≤ ∑ l : Fin n, ∑ m : Fin n, w l * w m * (Real.cos ((x l - x m) / 2)) ^ 2) ∧
  (∀ (K M : ℕ) (ε : ℝ) (w : Fin K → Fin M → ℝ) (x : Fin M → ℝ),
    0 < ε → ε ≤ 1 / 10 → (∀ j a, 0 ≤ w j a) →
    let Qstar : ℝ → ℂ := fun φ =>
      ∑ j : Fin K,
        (∑ a : Fin M, ((w j a : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((x a + ε * Real.sin (x a - φ) : ℝ) : ℂ))) ^ 2
    let c2 : ℂ := (1 / (2 * (Real.pi : ℂ))) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Qstar φ * Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ)))
    c2.im = 0 ∧
    (ε ^ 2 / 6) * (∑ j : Fin K, (∑ a : Fin M, w j a) ^ 2) ≤ c2.re)) := by
  have formula (n : ℕ) (w x : Fin n → ℝ) :
      (∑ i, ∑ j, w i*w j*Real.cos ((x i-x j)/2)^2) =
        1/2*((∑ i, w i)^2+‖∑ i, (w i:ℂ)*Complex.exp (Complex.I*(x i:ℂ))‖^2) := by
    let a (i) := (w i:ℂ)*Complex.exp (Complex.I*(x i:ℂ))
    have re (i) : (a i).re = w i * Real.cos (x i) := by
      unfold a
      rw [mul_comm Complex.I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
    have im (i) : (a i).im = w i * Real.sin (x i) := by
      unfold a
      rw [mul_comm Complex.I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
    change _ = 1/2*((∑ i, w i)^2+‖∑ i, a i‖^2)
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,pow_two]
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [re,re,im,im,Real.cos_sq]
    rw [show 2*((x i-x j)/2) = x i-x j by ring,Real.cos_sub]
    ring
  have lower (n : ℕ) (w x : Fin n → ℝ) :
      1/2*(∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*Real.cos ((x i-x j)/2)^2 := by
    rw [formula]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  refine ⟨fun n w x _ => ⟨formula n w x,lower n w x⟩,?_⟩
  intro K M ε w x ep eu hw Q c
  let u (a b : Fin M) := ε * Real.cos ((x a-x b)/2)
  let J (r : ℝ) := ∑' k : ℕ, ((-1:ℝ)^k)*r^(2*k+2) /
    ((k.factorial*(k+2).factorial:ℕ):ℝ)
  let R (j : Fin K) (a b : Fin M) := w j a * w j b * J (u a b)
  let F (j : Fin K) (a b : Fin M) (t : ℝ) :=
    ((w j a * w j b:ℝ):ℂ)*Complex.exp (Complex.I *
      ((x a+x b+ε*(Real.sin (x a-t)+Real.sin (x b-t))-2*t:ℝ):ℂ))
  have cf (j a b) : Continuous (F j a b) := by unfold F;fun_prop
  have q (t : ℝ) : Q t * Complex.exp (-Complex.I * ((2*t:ℝ):ℂ)) =
      ∑ j, ∑ a, ∑ b, F j a b t := by
    unfold Q
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [pow_two,sum_mul,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro b _
    unfold F
    rw [mul_mul_mul_comm _ (Complex.exp _) _ (Complex.exp _),← Complex.exp_add,
      mul_assoc,← Complex.exp_add]
    push_cast
    ring_nf
  have cc : c = ((∑ j, ∑ a, ∑ b, R j a b : ℝ):ℂ) := by
    unfold c
    simp_rw [q]
    rw [intervalIntegral.integral_finsetSum (f:=fun j t => ∑ a, ∑ b, F j a b t)
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_finsetSum (f:=fun a t => ∑ b, F j a b t)
      (fun a _ => Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_finsetSum (f:=F j a) (fun b _ =>
      (cf j a b).intervalIntegrable _ _),mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro b _
    unfold F R
    rw [intervalIntegral.integral_const_mul,mul_left_comm,Complex.ofReal_mul (w j a * w j b) (J (u a b))]
    exact congrArg (fun v : ℂ => ((w j a * w j b:ℝ):ℂ)*v) (integratedPhase (x a) (x b) ε)
  rw [cc,Complex.ofReal_im,Complex.ofReal_re,mul_sum]
  refine ⟨rfl,sum_le_sum ?_⟩
  intro j _
  calc
    _ = (ε^2/3)*(1/2*(∑ a, w j a)^2) := by ring
    _ ≤ (ε^2/3)*(∑ a, ∑ b, w j a*w j b*Real.cos ((x a-x b)/2)^2) :=
      mul_le_mul_of_nonneg_left (lower _ _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      have ub : |u a b| ≤ 1/10 := by
        unfold u
        rw [abs_mul,abs_of_pos ep]
        exact (mul_le_of_le_one_right ep.le (Real.abs_cos_le_one _)).trans eu
      have h : (u a b)^2/3 ≤ J (u a b) := (besselSmall _ ub).2.1
      apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg (hw j a) (hw j b)))
      unfold u
      exact le_of_eq (by ring)
