import Mathlib

open Filter Real

set_option maxHeartbeats 4900000 in
theorem Conjectures.Erdos.RedDilationRatioTwoLimitCount : (by
  classical
  exact
    ∃ A : Set ℕ, (∀ n ∈ A, 0 < n) ∧
      let V := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter fun n => n ∈ A).card:ℝ)
      let f := fun x : ℝ => V x * Real.log x / x
      (∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun x => V (c*x)/V x) Filter.atTop (nhds c)) ∧
      (∃ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun j => f (a j)) Filter.atTop (nhds 1)) ∧
      (∃ b : ℕ → ℝ, Filter.Tendsto b Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun j => f (b j)) Filter.atTop (nhds 3))) := by
  classical
  let q := fun x : ℝ => 2 + sin (log (log x))
  let F := fun x : ℝ => q x * x / log x
  let D := fun x : ℝ => (cos (log (log x)) + q x * (log x - 1)) / (log x)^2
  let C := exp 5
  have hC : 0 < C := exp_pos _
  have hq (x : ℝ) : 1 ≤ q x ∧ q x ≤ 3 := by
    unfold q
    constructor <;> linarith [neg_one_le_sin (log (log x)), sin_le_one (log (log x))]
  have hlog (x : ℝ) (hx : C ≤ x) : 5 ≤ log x := by
    simpa only [C, log_exp] using log_le_log hC hx
  have hf (x : ℝ) (hx : C ≤ x) : 0 ≤ F x := by
    have hx' := hC.trans_le hx
    have hl : 0 < log x := by linarith [hlog x hx]
    have hq' : 0 < q x := by linarith [(hq x).1]
    unfold F
    positivity
  have derivF (x : ℝ) (hx : C ≤ x) : HasDerivAt F (D x) x := by
    have hx0 := hC.trans_le hx
    have hl : 0 < log x := by linarith [hlog x hx]
    have hd := hasDerivAt_log hx0.ne'
    have h := ((((hd.log hl.ne').sin.const_add 2).mul (hasDerivAt_id' x)).div hd hl.ne')
    convert h using 1
    dsimp [D, q]
    field_simp
    ring
  have inc (x y : ℝ) (hx : C ≤ x) (hxy : x ≤ y) :
      F x ≤ F y ∧ F y - F x ≤ y-x := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨u,hu,hs⟩ := exists_hasDerivAt_eq_slope F D hlt
      (fun z hz => (derivF z (hx.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => derivF z (hx.trans hz.1.le))
    have hl := hlog u (hx.trans hu.1.le)
    have hc := neg_one_le_cos (log (log u))
    have hc' := cos_le_one (log (log u))
    obtain ⟨h1,h2⟩ := hq u
    have hpos : 0 < (log u)^2 := by nlinarith
    have hlo : 0 ≤ D u := div_nonneg (by nlinarith) hpos.le
    have hhi : D u ≤ 1 := (div_le_one hpos).mpr (by nlinarith)
    have he := (eq_div_iff (sub_pos.mpr hlt).ne').mp hs
    constructor <;> nlinarith
  let G := fun n : ℕ => ⌊F (max C (n:ℝ))⌋₊
  let A := {n : ℕ | 0 < n ∧ G (n-1) < G n}
  have hstep (n : ℕ) : G n ≤ G (n+1) ∧ G (n+1) ≤ G n + 1 := by
    let x := max C (n:ℝ)
    let y := max C ((n+1:ℕ):ℝ)
    have hxy : x ≤ y := max_le_max le_rfl (by exact_mod_cast Nat.le_succ n)
    have hxy' : y ≤ x+1 := by
      dsimp [y,x]
      push_cast
      exact max_le (by linarith [le_max_left C (n:ℝ)]) (by linarith [le_max_right C (n:ℝ)])
    obtain ⟨h1,h2⟩ := inc x y (le_max_left _ _) hxy
    refine ⟨Nat.floor_mono h1, ?_⟩
    have hfl := Nat.floor_le (hf y (le_max_left _ _))
    have hfx := Nat.lt_floor_add_one (F x)
    have hgt : (G (n+1):ℝ) < G n + (2:ℝ) := by
      change (⌊F y⌋₊:ℝ) < ⌊F x⌋₊ + 2
      linarith
    have hh : G (n+1) < G n + 2 := by exact_mod_cast hgt
    omega
  have count (n : ℕ) :
      ((Finset.Icc 1 n).filter (fun i => i ∈ A)).card + G 0 = G n := by
    have hs : ((Finset.Icc 1 n).filter (fun i => i ∈ A)).card =
        ∑ i ∈ Finset.Icc 1 n, if i ∈ A then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hs]
    clear hs
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      have iffA : n+1 ∈ A ↔ G n < G (n+1) := by simp [A]
      have hn := hstep n
      rw [add_right_comm _ _ (G 0), ih]
      by_cases h : G n < G (n+1)
      · rw [ite_eq_left (iffA.mpr h)]
        omega
      · rw [ite_eq_right (mt iffA.mp h)]
        omega
  refine ⟨A, (fun _ ha => ha.1), ?_⟩
  intro V f
  have hV (x : ℝ) (hx : C + 1 ≤ x) :
      0 ≤ F x - V x ∧ F x - V x ≤ (G 0:ℝ)+2 := by
    let n := ⌊x⌋₊
    have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
    have hn : C ≤ n := by linarith
    obtain ⟨hs,hs'⟩ := inc n x hn hnx
    have hfl := Nat.floor_le (hf n hn)
    have hfx := Nat.lt_floor_add_one (F n)
    have he : V x + (G 0:ℝ) = (G n:ℝ) := by
      have hh := congrArg (fun a : ℕ => (a:ℝ)) (count ⌊x⌋₊)
      change (((((Finset.Icc 1 ⌊x⌋₊).filter (fun i => i ∈ A)).card + G 0 : ℕ) : ℝ)) = _ at hh
      rw [Nat.cast_add] at hh
      have hVexact : V x = (((Finset.Icc 1 ⌊x⌋₊).filter (fun i => i ∈ A)).card : ℝ) := by
        unfold V
        apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
        ext i
        simp only [Finset.mem_filter]
      rw [hVexact]
      exact hh
    have hg : G n = ⌊F n⌋₊ := by unfold G; rw [max_eq_right hn]
    rw [hg] at he
    constructor <;> linarith [show 0 ≤ (G 0:ℝ) by positivity]
  have trap (g r : ℝ → ℝ) (hr : Tendsto r atTop (nhds 0))
      (h : ∀ᶠ x in atTop, |g x| ≤ r x) : Tendsto g atTop (nhds 0) := by
    have hn := hr.neg
    rw [neg_zero] at hn
    exact hn.squeeze' hr (h.mono fun _ hx => (abs_le.mp hx).1) (h.mono fun _ hx => (abs_le.mp hx).2)
  have err : Tendsto (fun x => f x - q x) atTop (nhds 0) := by
    let r := fun x => ((G 0:ℝ)+2) * (log x/x)
    have hr : Tendsto r atTop (nhds 0) := by
      simpa only [r, id_eq, mul_zero] using
        isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((G 0:ℝ)+2)
    refine trap _ r hr ?_
    filter_upwards [eventually_ge_atTop (C+1)] with x hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < log x := by linarith [hlog x (by linarith)]
    have he : f x - q x = -(F x - V x)*(log x/x) := by
      unfold f F
      field_simp
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (hV x hx).1, abs_of_pos (div_pos hl hx0)]
    exact mul_le_mul_of_nonneg_right (hV x hx).2 (div_pos hl hx0).le
  have hhalf : ∀ᶠ x in atTop, 1/2 ≤ f x := by
    filter_upwards [err.eventually_const_lt (by norm_num : -(1:ℝ)/2 < 0)] with x h
    linarith [(hq x).1]
  have limits (t : ℝ) : ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧
      Tendsto (fun j => f (a j)) atTop (nhds (2+sin t)) := by
    let a := fun j : ℕ => exp (exp (t + (j:ℝ)*(2*π)))
    have ha : Tendsto a atTop atTop := by
      refine tendsto_exp_atTop.comp (tendsto_exp_atTop.comp ?_)
      exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    refine ⟨a,ha,?_⟩
    have h := (err.comp ha).add_const (2+sin t)
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change f (a j) - q (a j) + (2+sin t) = f (a j)
    unfold q a
    rw [log_exp,log_exp,sin_add_nat_mul_two_pi]
    ring
  have low := limits (-(π/2))
  have high := limits (π/2)
  rw [sin_neg, sin_pi_div_two, show (2:ℝ) + -1 = 1 by norm_num] at low
  rw [sin_pi_div_two, show (2:ℝ) + 1 = 3 by norm_num] at high
  refine ⟨?_,low,high⟩
  intro c hc
  have hcX : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hratio : Tendsto (fun x => log (c*x)/log x) atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := log c)).div_atTop tendsto_log_atTop).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hl := log_pos hx
    rw [log_mul hc.ne' hx0.ne']
    field_simp
  have hd : Tendsto (fun x => log (log (c*x)) - log (log x)) atTop (nhds 0) := by
    have h := hratio.log (by norm_num : (1:ℝ) ≠ 0)
    rw [log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hcX.eventually (eventually_gt_atTop 1)] with x hx hcx
    exact log_div (log_pos hcx).ne' (log_pos hx).ne'
  have hqdiff : Tendsto (fun x => q (c*x) - q x) atTop (nhds 0) := by
    have h := hd.abs
    rw [abs_zero] at h
    refine trap _ _ h (Eventually.of_forall fun x => ?_)
    simp only [q, add_sub_add_left_eq_sub]
    exact Real.abs_sin_sub_sin_le _ _
  have hdiff : Tendsto (fun x => f (c*x)-f x) atTop (nhds 0) := by
    have h := ((err.comp hcX).sub err).add hqdiff
    rw [sub_zero,add_zero] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    change (f (c*x)-q (c*x))-(f x-q x)+(q (c*x)-q x) = f (c*x)-f x
    ring
  have hrel : Tendsto (fun x => (f (c*x)-f x)/f x) atTop (nhds 0) := by
    have h := hdiff.abs.const_mul 2
    rw [abs_zero,mul_zero] at h
    refine trap _ _ h ?_
    filter_upwards [hhalf] with x hx
    have hpos : 0 < f x := by linarith
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [abs_nonneg (f (c*x)-f x)]
  have hw := ((hrel.add_const 1).const_mul c).div hratio (by norm_num)
  rw [zero_add,mul_one,div_one] at hw
  refine hw.congr' ?_
  filter_upwards [hhalf, eventually_gt_atTop 1, hcX.eventually (eventually_gt_atTop 1)] with x hh hx hcx
  have hx0 : 0 < x := by linarith
  have hcx0 : 0 < c*x := by linarith
  have hl := log_pos hx
  have hl' := log_pos hcx
  have hv : V x ≠ 0 := by
    intro hz
    unfold f at hh
    rw [hz,zero_mul,zero_div] at hh
    norm_num at hh
  change c * ((f (c*x) - f x) / f x + 1) / (log (c*x)/log x) = V (c*x) / V x
  unfold f
  field_simp
  ring
