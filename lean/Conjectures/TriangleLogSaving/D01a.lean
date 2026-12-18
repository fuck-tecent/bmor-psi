import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open intervalIntegral

theorem Conjectures.TriangleLogSaving.D01a : (∀ (t D : ℝ) (n : ℕ) (γ : Fin n → ℝ),
  2 * Real.exp 1 ≤ t → 0 < D → D ≤ 2 →
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let F : ℝ → ℝ := fun α =>
    (2 * Real.pi / (t * Real.log t)) *
      (∑ j : Fin n, ∑ k : Fin n,
        (w (γ j - γ k) : ℂ) *
          Complex.exp (Complex.I * ((α * (γ j - γ k) * Real.log t : ℝ) : ℂ))).re
  let K : ℝ := max 1 (D * Real.log t / Real.pi)
  let r : ℝ → ℝ := fun u =>
    if u = 0 then 1 else (Real.sin (Real.pi * u / K) / (Real.pi * u / K)) ^ 2
  (∀ α : ℝ, |α| ≤ 1 → F α ≤ 2 * Real.rpow t (-2 * |α|) * Real.log t + 2 * |α| + 1) →
  ((∑ j : Fin n, ∑ k : Fin n,
      w (γ j - γ k) * r ((γ j - γ k) * Real.log t / (2 * Real.pi))) =
    (t * Real.log t / (2 * Real.pi)) *
      ∫ α in (-1 / K)..(1 / K), F α * (K * (1 - K * |α|))) ∧
  ((((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n => |γ p.1 - γ p.2| ≤ D)).card : ℝ)
    ≤ 5 * t * Real.log t * (1 + D * Real.log t))) := by
  intro t D n γ ht hd hd2 w F K r upper
  have pi3 := Real.pi_gt_three
  have pp := Real.pi_pos
  have tp := lt_of_lt_of_le (by positivity : 0 < 2*Real.exp 1) ht
  have lp : 0 < Real.log t := Real.log_pos (by linarith [Real.one_le_exp_iff.mpr (zero_le_one : (0:ℝ) ≤ 1)])
  have k1 : 1 ≤ K := le_max_left _ _
  have kp : 0 < K := by linarith
  let a := 1/K
  have ap : 0 < a := by unfold a; positivity
  let W := fun x : ℝ => K * (1-K*|x|)
  let C := fun b x : ℝ => Real.cos (x*b)*W x
  have wc : Continuous W := by unfold W; fun_prop
  have cc (b : ℝ) : Continuous (C b) := by unfold C; fun_prop
  have symmInt (g : ℝ → ℝ) (cg : Continuous g) (even : ∀ x, g (-x) = g x) :
      (∫ x in (-1/K)..(1/K), g x) = 2*∫ x in (0:ℝ)..a, g x := by
    rw [neg_div]
    change (∫ x in (-a)..a, g x) = _
    rw [← integral_add_adjacent_intervals (cg.intervalIntegrable (-a) 0) (cg.intervalIntegrable 0 a)]
    have h := integral_comp_neg (a := 0) (b := a) g
    simp only [even, neg_zero] at h
    linarith
  have flat : (∫ x in (0:ℝ)..a, W x) = 1/2 := by
    let U := fun x : ℝ => K*x - K^2*x^2/2
    have du (x : ℝ) (hx : x ∈ Set.uIcc 0 a) : HasDerivAt U (W x) x := by
      rw [Set.uIcc_of_le ap.le] at hx
      unfold W
      rw [abs_of_nonneg hx.1]
      convert ((hasDerivAt_id' x).const_mul K).sub ((((hasDerivAt_id' x).pow 2).const_mul (K^2)).div_const 2) using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt du (wc.intervalIntegrable _ _)]
    unfold U a
    field_simp
    <;> ring
  have kernel (b : ℝ) : (∫ x in (-1/K)..(1/K), C b x) = r (b/(2*Real.pi)) := by
    rw [symmInt _ (cc b) (fun x => by simp [C, W,neg_mul])]
    by_cases hb : b = 0
    · simp [hb,C,r,flat]
    let U := fun x => K*(1-K*x)*Real.sin (x*b)/b - K^2*Real.cos (x*b)/b^2
    have du (x : ℝ) (hx : x ∈ Set.uIcc 0 a) : HasDerivAt U (C b x) x := by
      rw [Set.uIcc_of_le ap.le] at hx
      have dx := (hasDerivAt_id' x).mul_const b
      have hv := (((hasDerivAt_id' x).const_mul K).const_sub 1).const_mul K
      unfold C W
      rw [abs_of_nonneg hx.1]
      convert ((hv.mul dx.sin).div_const b).sub ((dx.cos.const_mul (K^2)).div_const (b^2)) using 1
      field_simp
      <;> ring
    rw [integral_eq_sub_of_hasDerivAt du ((cc b).intervalIntegrable _ _)]
    unfold U a r
    rw [if_neg (div_ne_zero hb (by positivity)), show Real.pi*(b/(2*Real.pi))/K = b/(2*K) by field_simp,
      show 1/K*b = 2*(b/(2*K)) by field_simp, Real.cos_two_mul', zero_mul, Real.sin_zero, Real.cos_zero]
    have h := Real.sin_sq_add_cos_sq (b/(2*K))
    rw [show Real.cos (b/(2*K))^2 = 1-Real.sin (b/(2*K))^2 by linarith]
    field_simp
    <;> ring
  let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  let d := fun p : Fin n × Fin n => γ p.1 - γ p.2
  let b := fun p => d p * Real.log t
  let T := fun p => w (d p) * r (b p/(2*Real.pi))
  let H := fun x => F x * W x
  let A := 2*Real.pi/(t*Real.log t)
  let V := fun p x => w (d p) * C (b p) x
  have vc (p) : Continuous (V p) := continuous_const.mul (cc _)
  have he : H = fun x => A * ∑ p ∈ U, V p x := by
    funext x
    unfold H F A U
    rw [Finset.sum_product, mul_assoc, Complex.re_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [V, C, b, d, Complex.exp_re, mul_assoc]
  have hcont : Continuous H := by
    rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun p _ => vc p)
  have even (x : ℝ) : H (-x) = H x := by
    rw [he]
    simp [V, C, W, neg_mul]
  let I := ∫ x in (-1/K)..(1/K), H x
  have iden : ∑ p ∈ U, T p = (t*Real.log t/(2*Real.pi))*I := by
    have ie : I = A * ∑ p ∈ U, T p := by
      unfold I
      rw [he, integral_const_mul, integral_finsetSum (fun p _ => (vc p).intervalIntegrable _ _)]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      unfold V T
      rw [integral_const_mul,kernel]
    rw [ie, ← mul_assoc, show (t*Real.log t/(2*Real.pi))*A = 1 by unfold A; field_simp, one_mul]
  constructor
  · rw [show (∑ j : Fin n, ∑ k : Fin n, w (γ j - γ k) * r ((γ j - γ k)*Real.log t/(2*Real.pi))) =
        ∑ p ∈ U, T p by unfold U; rw [Finset.sum_product]]
    exact iden
  have ai : a ≤ 1 := (div_le_one kp).mpr k1
  let E := fun x : ℝ => Real.exp (Real.log t * (-2*x))
  let G := fun x => -K * E x
  let G' := fun x => (2 * E x * Real.log t) * K
  have dg (x : ℝ) : HasDerivAt G (G' x) x := by
    convert ((((hasDerivAt_id' x).const_mul (-2)).const_mul (Real.log t)).exp.const_mul (-K)) using 1
    unfold G' E
    ring
  have cg : Continuous G' := by unfold G' E; fun_prop
  have main : I ≤ 2*K + 3 := by
    have cmp : (∫ x in (0:ℝ)..a, H x) ≤ ∫ x in (0:ℝ)..a, G' x + 3 * W x := by
      apply integral_mono_on ap.le (hcont.intervalIntegrable _ _)
        ((cg.add (continuous_const.mul wc)).intervalIntegrable _ _)
      intro x hx
      have h1 := hx.2.trans ai
      have hw : 0 ≤ W x := by
        unfold W
        rw [abs_of_nonneg hx.1]
        exact mul_nonneg kp.le (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ kp).mp hx.2))
      have hk : W x ≤ K := mul_le_of_le_one_right kp.le (by
        exact sub_le_self _ (mul_nonneg kp.le (abs_nonneg _)))
      have hf := upper x (by rw [abs_of_nonneg hx.1]; exact h1)
      rw [abs_of_nonneg hx.1, Real.rpow_eq_pow, Real.rpow_def_of_pos tp] at hf
      have hf' : F x ≤ 2*E x * Real.log t + 3 := by unfold E; linarith
      change F x * W x ≤ G' x + 3 * W x
      refine (mul_le_mul_of_nonneg_right hf' hw).trans ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hk (by unfold E; positivity)) le_rfl
    rw [integral_add (cg.intervalIntegrable _ _) ((wc.intervalIntegrable _ _).const_mul 3),
      integral_const_mul,flat,integral_eq_sub_of_hasDerivAt (fun x _ => dg x)
        (cg.intervalIntegrable _ _)] at cmp
    have g0 : G 0 = -K := by simp [G,E]
    have ga : G a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith : -K ≤ 0) (Real.exp_pos _).le
    unfold I
    rw [symmInt H hcont even]
    linarith
  let S := U.filter (fun p => |d p| ≤ D)
  have near (p) (hp : p ∈ S) : 1/6 ≤ T p := by
    have h := (Finset.mem_filter.mp hp).2
    have h2 : (d p)^2 ≤ 4 := by
      have ha := pow_le_pow_left₀ (abs_nonneg _) (h.trans hd2) 2
      rw [sq_abs] at ha
      norm_num at ha
      exact ha
    have hw : 1/2 ≤ w (d p) := by
      unfold w
      rw [le_div_iff₀ (by positivity : 0 < 4 + (d p)^2)]
      linarith
    have hr : 1/3 ≤ r (b p/(2*Real.pi)) := by
      unfold r
      split
      · norm_num
      next hn =>
        let y := Real.pi * (b p/(2*Real.pi)) / K
        have yn : y ≠ 0 := div_ne_zero (mul_ne_zero pp.ne' hn) kp.ne'
        have hy : |y| ≤ Real.pi/2 := by
          rw [show y = d p * Real.log t / (2*K) by unfold y b; field_simp, abs_div,
            abs_mul, abs_of_pos lp, abs_of_pos (by positivity : 0 < 2*K)]
          apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
          have hk := (div_le_iff₀ pp).mp (show D*Real.log t/Real.pi ≤ K from le_max_right _ _)
          nlinarith only [hk, mul_le_mul_of_nonneg_right h lp.le]
        have hs : 2/Real.pi ≤ |Real.sin y / y| := by
          rw [abs_div]
          exact (le_div_iff₀ (abs_pos.mpr yn)).mpr (Real.mul_abs_le_abs_sin hy)
        have sq := pow_le_pow_left₀ (by positivity) hs 2
        rw [sq_abs] at sq
        refine le_trans ?_ sq
        rw [div_pow, le_div_iff₀ (by positivity : 0 < Real.pi^2)]
        nlinarith only [Real.pi_lt_d2,pp]
    refine le_trans ?_ (mul_le_mul hw hr (by norm_num) (by linarith : 0 ≤ w (d p)))
    norm_num
  have cnt : (S.card:ℝ) * (1/6) ≤ ∑ p ∈ U, T p := by
    have h := Finset.sum_le_sum near
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => by unfold T w r; split <;> positivity))
  rw [iden] at cnt
  have hk : K ≤ 1 + D * Real.log t := by
    unfold K
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    exact (div_le_self (by positivity) (by linarith : 1 ≤ Real.pi)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hh : I ≤ 5*(1 + D * Real.log t) := by nlinarith [mul_pos hd lp]
  have fm : t*Real.log t/(2*Real.pi) ≤ t*Real.log t/6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hle := cnt.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (mul_le_mul_of_nonneg_right fm (by positivity)))
  change (S.card:ℝ) ≤ _
  linarith only [hle]
