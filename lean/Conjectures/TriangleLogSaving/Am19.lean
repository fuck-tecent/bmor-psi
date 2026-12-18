import Mathlib

/- Integrate a smooth nonnegative bump with plateau of length 3/4.
   Its normalized primitive gives smooth angles from zero to pi/2.
   The j-th window is sin(A_j) cos(A_{j+1}), with disjoint interiors
   of successive transition regions. Thus the window squares telescope. -/


open MeasureTheory

noncomputable section

namespace Windows19

lemma major :
    ∃ k : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n k) ∧
    (∀ x, 0 ≤ k x) ∧ (∀ x ∈ Set.Icc (0:ℝ) (Real.log 2), 1 ≤ k x) ∧
    (∀ x ∉ Set.Icc (-3/10:ℝ) (Real.log 2 + 3/10), k x = 0) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let k : ContDiffBump (Real.log 2/2) :=
    ⟨Real.log 2/2, Real.log 2/2 + 3/10, by positivity, by linarith⟩
  refine ⟨k, fun n => k.contDiff (n:=(n:ℕ∞)), fun _ => k.nonneg, ?_, ?_⟩
  · intro x hx
    apply le_of_eq
    symm
    apply k.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(Real.log 2/2) ≤ _ ∧ _ ≤ Real.log 2/2
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    apply k.zero_of_le_dist
    rw [Real.dist_eq, le_abs]
    change Real.log 2/2 + 3/10 ≤ _ ∨ Real.log 2/2 + 3/10 ≤ _
    by_cases h' : x < -3/10
    · right; linarith
    · have hs := lt_of_not_ge (fun he => hx ⟨le_of_not_gt h',he⟩)
      left; linarith

def bump : ContDiffBump (1/2 : ℝ) := ⟨3/8,1/2,by norm_num,by norm_num⟩

def prim (x : ℝ) := ∫ y in (0:ℝ)..x, bump y

lemma db (x : ℝ) : HasDerivAt prim (bump x) x :=
  intervalIntegral.integral_hasDerivAt_right (bump.continuous.intervalIntegrable 0 x)
    (bump.continuous.stronglyMeasurableAtFilter _ _) bump.continuous.continuousAt

lemma smooth (n : ℕ) : ContDiff ℝ n prim := by
  have h : Differentiable ℝ prim := fun x => (db x).differentiableAt
  cases n with
  | zero => simpa using h.continuous
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨h, fun he => False.elim (by simp at he), ?_⟩
    rw [show deriv prim = bump from funext (fun x => (db x).deriv)]
    exact bump.contDiff (n:=(n:ℕ∞))

lemma pmono : Monotone prim :=
  monotone_of_hasDerivAt_nonneg db (fun _ => bump.nonneg)

lemma pzero {x : ℝ} (hx : x ≤ 0) : prim x = 0 := by
  have h : Set.EqOn (bump : ℝ → ℝ) (fun _ => 0) (Set.uIcc 0 x) := by
    rw [Set.uIcc_comm, Set.uIcc_of_le hx]
    intro y hy
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    exact (show (1:ℝ)/2 ≤ -(y-1/2) by linarith [hy.2]).trans (neg_le_abs _)
  exact (intervalIntegral.integral_congr h).trans intervalIntegral.integral_zero

lemma pone {x : ℝ} (hx : 1 ≤ x) : prim x = prim 1 := by
  have h : Set.EqOn (bump : ℝ → ℝ) (fun _ => 0) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    intro y hy
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    exact (show (1:ℝ)/2 ≤ y-1/2 by linarith [hy.1]).trans (le_abs_self _)
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (bump.continuous.intervalIntegrable 0 1)
    (bump.continuous.intervalIntegrable 1 x), intervalIntegral.integral_congr h,
    intervalIntegral.integral_zero, add_zero]

lemma mass : 3/4 ≤ prim 1 := by
  have h : Set.EqOn (bump : ℝ → ℝ) (fun _ => 1) (Set.uIcc (1/8) (7/8)) := by
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/8 ≤ 7/8)]
    intro y hy
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(3/8:ℝ) ≤ _ ∧ _ ≤ 3/8
    constructor <;> linarith [hy.1,hy.2]
  have hm := intervalIntegral.integral_mono_interval (μ:=volume) (f:=(bump : ℝ → ℝ))
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 7/8)
    (by norm_num : (7:ℝ)/8 ≤ 1) (Filter.Eventually.of_forall (fun _ => bump.nonneg))
    (bump.continuous.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const] at hm
  unfold prim
  norm_num at hm ⊢
  exact hm

end Windows19

end


noncomputable section

namespace Windows19

lemma pos : 0 < prim 1 := by linarith [mass]

def angle (a d x : ℝ) := (Real.pi/2) * prim ((x-a)/d) / prim 1

lemma angle_smooth (a d : ℝ) (n : ℕ) : ContDiff ℝ n (angle a d) :=
  (contDiff_const.mul ((smooth n).comp ((contDiff_id.sub contDiff_const).div_const d))).div_const _

lemma bounds (a d x : ℝ) : 0 ≤ angle a d x ∧ angle a d x ≤ Real.pi/2 := by
  let y := (x-a)/d
  have h : 0 ≤ prim y := by
    rcases le_total y 0 with h|h
    · exact (pzero h).ge
    · exact (pzero (le_refl 0)).ge.trans (pmono h)
  have h' : prim y ≤ prim 1 := by
    rcases le_total y 1 with h|h
    · exact pmono h
    · exact (pone h).le
  exact ⟨div_nonneg (mul_nonneg (by positivity) h) pos.le,
    (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left h' (by positivity))⟩

lemma left {a d x : ℝ} (hd : 0 < d) (hx : x ≤ a) : angle a d x = 0 := by
  rw [angle, pzero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le), mul_zero, zero_div]

lemma right {a d x : ℝ} (hd : 0 < d) (hx : a+d ≤ x) : angle a d x = Real.pi/2 := by
  rw [angle, pone ((one_le_div hd).mpr (by linarith : d ≤ x-a)), mul_div_cancel_right₀ _ pos.ne']

lemma slope (a d x l : ℝ) (hd : 0 < d) (hl : 0 < l) (hr : l ≤ 3*d) :
    ∃ v, HasDerivAt (angle a d) v x ∧ 0 ≤ v ∧ v ≤ 8/l := by
  have h : HasDerivAt (fun t => (t-a)/d) (1/d) x :=
    ((hasDerivAt_id' x).sub_const a).div_const d
  refine ⟨_, (((db _).comp x h).const_mul (Real.pi/2)).div_const (prim 1), ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by positivity)
      (mul_nonneg bump.nonneg (by positivity))) pos.le
  · rw [div_le_div_iff₀ pos hl]
    field_simp
    have hp := Real.pi_lt_four
    have hb : bump ((x-a)/d) ≤ 1 := bump.le_one
    have h1 := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    rw [mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hp.le) hl.le
    have h3 := mul_le_mul_of_nonneg_right mass hd.le
    nlinarith

lemma signs (a d x : ℝ) : 0 ≤ Real.sin (angle a d x) ∧ 0 ≤ Real.cos (angle a d x) := by
  obtain ⟨ha,hb⟩ := bounds a d x
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hb⟩⟩

lemma product_bound {a d b e l : ℝ} (x : ℝ) (hd : 0 < d) (he : 0 < e)
    (hl : 0 < l) (hr : l ≤ 3*d) (hr' : l ≤ 3*e) :
    |deriv (fun t => Real.sin (angle a d t) * Real.cos (angle b e t)) x| ≤ 8/l := by
  obtain ⟨v,hv,hv0,hv8⟩ := slope a d x l hd hl hr
  obtain ⟨w,hw,hw0,hw8⟩ := slope b e x l he hl hr'
  obtain ⟨ha,hc⟩ := signs a d x
  obtain ⟨hb,hf⟩ := signs b e x
  rw [(hv.sin.fun_mul hw.cos).deriv, neg_mul, mul_neg, abs_le]
  have h1 := (mul_le_of_le_one_right (mul_nonneg hc hv0)
    (Real.cos_le_one (angle b e x))).trans
      ((mul_le_of_le_one_left hv0 (Real.cos_le_one (angle a d x))).trans hv8)
  have h2 := (mul_le_of_le_one_left (mul_nonneg hb hw0)
    (Real.sin_le_one (angle a d x))).trans
      ((mul_le_of_le_one_left hw0 (Real.sin_le_one (angle b e x))).trans hw8)
  constructor <;> linarith [mul_nonneg (mul_nonneg hc hv0) hf,
    mul_nonneg ha (mul_nonneg hb hw0)]

end Windows19

end


open Filter

noncomputable section

namespace Windows19

def grid (c T : ℝ) : ℕ → ℝ
  | 0 => T
  | j+1 => grid c T j + c * Real.sqrt (grid c T j) / 2

lemma grid_data (c T : ℝ) (hc : 1 ≤ c) (hc4 : c ≤ 4) (hT : 10 ≤ T) :
    let t := grid c T
    let l := fun j => c * Real.sqrt (t j)
    let d := fun j => l (j-1)/2
    (∀ j : ℕ, (j:ℝ) ≤ t j) ∧ ∀ j, 0 < l j ∧ 0 < d j ∧
      t j + d j ≤ t (j+1) ∧ l j ≤ 3 * d j := by
  intro t l d
  have step (j : ℕ) : t (j+1) = t j + l j/2 := rfl
  have hc0 : 0 < c := by linarith
  have h (j : ℕ) : 10 + (j:ℝ) ≤ t j := by
    induction j with
    | zero => simpa [t,grid] using hT
    | succ j ih =>
      have h1 : 2 ≤ Real.sqrt (t j) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have h2 : 1*2 ≤ l j := mul_le_mul hc h1 (by norm_num) hc0.le
      rw [step, Nat.cast_succ]
      linarith
  have hl (j : ℕ) : 0 < l j :=
    mul_pos hc0 (Real.sqrt_pos.mpr (by linarith [h j]))
  refine ⟨fun j => by linarith [h j], fun j => ⟨hl j, half_pos (hl _), ?_, ?_⟩⟩
  · rw [step]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hc0.le
    apply Real.sqrt_le_sqrt
    cases j with
    | zero => exact le_rfl
    | succ j =>
      change t j ≤ t (j+1)
      rw [step]
      linarith [hl j]
  · cases j with
    | zero => change l 0 ≤ 3*(l 0/2); linarith [hl 0]
    | succ j =>
      have ht : 0 ≤ t j := by linarith [h j]
      have hr : 2 ≤ Real.sqrt (t j) := (Real.le_sqrt (by norm_num) ht).mpr (by linarith [h j])
      have hs : Real.sqrt (t (j+1)) ≤ 3 * Real.sqrt (t j) / 2 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [step]
        unfold l
        nlinarith [h j, Real.sq_sqrt ht, mul_le_mul_of_nonneg_right hc4 (Real.sqrt_nonneg (t j))]
      change c * Real.sqrt (t (j+1)) ≤ 3*(c * Real.sqrt (t j)/2)
      linarith [mul_le_mul_of_nonneg_left hs hc0.le]

end Windows19

end


open Filter

noncomputable section

namespace Windows19

theorem cover (c T : ℝ) (hc : 1 ≤ c) (hc4 : c ≤ 4) (hT : 10 ≤ T) :
    ∃ (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ),
    let l := fun j => c * Real.sqrt (t j)
    t 0 = T ∧ (∀ j, t (j+1) = t j + l j/2) ∧
    (∀ j, (∀ n : ℕ, ContDiff ℝ n (φ j)) ∧ ∀ x, 0 ≤ φ j x ∧
      (x ∉ Set.Icc (t j) (t j+l j) → φ j x = 0) ∧ |deriv (φ j) x| ≤ 8 / l j) ∧
    (∀ R : ℝ, {j | t j ≤ R}.Finite) ∧
    ∀ x : ℝ, T + l 0 ≤ x → ∑' j, (φ j x)^2 = 1 := by
  let t := grid c T
  let l := fun j => c * Real.sqrt (t j)
  let d := fun j => l (j-1)/2
  let A := fun j => angle (t j) (d j)
  let φ := fun j x => Real.sin (A j x) * Real.cos (A (j+1) x)
  have h₁ : ∀ j : ℕ, (j:ℝ) ≤ t j := (grid_data c T hc hc4 hT).1
  have h₂ (j : ℕ) : 0 < l j ∧ 0 < d j ∧ t j + d j ≤ t (j+1) ∧ l j ≤ 3 * d j :=
    (grid_data c T hc hc4 hT).2 j
  have h₃ (j : ℕ) : t (j+1) + d (j+1) = t j + l j := by
    change t j + l j/2 + l j/2 = _
    ring
  refine ⟨t, φ, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro j
    constructor
    · intro n
      exact (angle_smooth _ _ n).sin.mul (angle_smooth _ _ n).cos
    intro x
    obtain ⟨hl,hd,_,hr⟩ := h₂ j
    have hd' := (h₂ (j+1)).2.1
    have hr' : l j ≤ 3*d (j+1) := by change l j ≤ 3*(l j/2); linarith
    refine ⟨mul_nonneg (signs _ _ _).1 (signs _ _ _).2, ?_, product_bound x hd hd' hl hr hr'⟩
    intro hx
    by_cases h' : x ≤ t j
    · simp [φ, A, left hd h']
    · have hs : t (j+1) + d (j+1) ≤ x := by
        rw [h₃]
        exact le_of_not_gt fun h => hx ⟨le_of_not_ge h',h.le⟩
      simp [φ, A, right hd' hs]
  · intro R
    obtain ⟨N,hN⟩ := exists_nat_gt R
    exact (Set.finite_le_nat N).subset (fun j hj =>
      Nat.cast_le.mp ((h₁ j).trans ((show t j ≤ R from hj).trans hN.le)))
  · intro x hx
    let p := fun j => Real.sin (A j x)^2
    have hp0 : p 0 = 1 := by
      have hs : t 0 + d 0 ≤ x := by
        change T + l 0 / 2 ≤ x
        change T + l 0 ≤ x at hx
        linarith [(h₂ 0).1]
      simp [p, A, right (h₂ 0).2.1 hs]
    have hp (j : ℕ) : (φ j x)^2 = p j - p (j+1) := by
      by_cases hj : x ≤ t (j+1)
      · simp [φ, p, A, left (h₂ (j+1)).2.1 hj]
      · have hs : t j + d j ≤ x := (h₂ j).2.2.1.trans (le_of_not_ge hj)
        simp only [φ, p, A, right (h₂ j).2.1 hs, Real.sin_pi_div_two, one_mul, one_pow]
        linarith [Real.sin_sq_add_cos_sq (angle (t (j+1)) (d (j+1)) x)]
    apply HasSum.tsum_eq
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sq_nonneg (φ i x))]
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with j hj
    have hxj : x ≤ t j := hN.le.trans ((Nat.cast_le.mpr hj).trans (h₁ j))
    simp_rw [hp]
    rw [Finset.sum_range_sub', hp0]
    simp [p, A, left (h₂ j).2.1 hxj]

end Windows19

end

theorem Conjectures.TriangleLogSaving.Am19 : open MeasureTheory in
open scoped Classical in
(∃ k : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n k) ∧
 (∀ x, 0 ≤ k x) ∧ (∀ x ∈ Set.Icc (0:ℝ) (Real.log 2), 1 ≤ k x) ∧
 (∀ x ∉ Set.Icc (-3/10:ℝ) (Real.log 2 + 3/10), k x = 0)) ∧
∀ c T : ℝ, 1 ≤ c → c ≤ 4 → 10 ≤ T →
∃ (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ),
let l := fun j => c * Real.sqrt (t j)
t 0 = T ∧ (∀ j, t (j+1) = t j + l j/2) ∧
(∀ j, (∀ n : ℕ, ContDiff ℝ n (φ j)) ∧ ∀ x, 0 ≤ φ j x ∧
  (x ∉ Set.Icc (t j) (t j+l j) → φ j x = 0) ∧ |deriv (φ j) x| ≤ 8 / l j) ∧
(∀ R : ℝ, {j | t j ≤ R}.Finite) ∧
∀ x : ℝ, T + l 0 ≤ x → ∑' j, (φ j x)^2 = 1 := by
  exact ⟨Windows19.major, Windows19.cover⟩
