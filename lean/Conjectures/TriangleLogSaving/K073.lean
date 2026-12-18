import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology Set MeasureTheory intervalIntegral

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.K073 : ((∀ N : ℝ, Real.exp 20 ≤ N →
    let L : ℝ := Real.log (N / 2)
    let b : ℝ := Real.sqrt (N / 2) / L
    (L ^ 2 / (2 * Real.pi)) *
      (∫ u in Set.Icc (10 : ℝ) b, (Real.log (u / (2 * Real.pi)) / L) ^ 2 / u)
      = (1 / (6 * Real.pi)) *
          ((Real.log (b / (2 * Real.pi))) ^ 3 - (Real.log (10 / (2 * Real.pi))) ^ 3)) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ N0 : ℝ, Real.exp 20 ≤ N0 ∧
      ∀ N : ℝ, N0 ≤ N →
        let L : ℝ := Real.log (N / 2)
        let b : ℝ := Real.sqrt (N / 2) / L
        |((L ^ 2 / (2 * Real.pi)) *
            (∫ u in Set.Icc (10 : ℝ) b, (Real.log (u / (2 * Real.pi)) / L) ^ 2 / u)) / (L ^ 3)
          - 1 / (48 * Real.pi)| ≤ ε)) := by
  have big (N : ℝ) (h : Real.exp 20 ≤ N) : 19 ≤ Real.log (N/2) := by
    have np := (Real.exp_pos 20).trans_le h
    rw [Real.log_div np.ne' (by norm_num)]
    linarith [(Real.le_log_iff_exp_le np).mpr h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have form (N : ℝ) (h : Real.exp 20 ≤ N) :
      let L := Real.log (N/2)
      let b := Real.sqrt (N/2)/L
      (L^2 / (2*Real.pi)) * (∫ u in Icc (10:ℝ) b, (Real.log (u/(2*Real.pi))/L)^2/u) =
        (1/(6*Real.pi))*((Real.log (b/(2*Real.pi)))^3-(Real.log (10/(2*Real.pi)))^3) := by
    intro L b
    have np := (Real.exp_pos 20).trans_le h
    have ll : 19 ≤ L := big N h
    have lp : 0 < L := by linarith
    have bb : 10 ≤ b := by
      apply (le_div_iff₀ lp).mpr
      apply (Real.le_sqrt (by positivity) (by positivity : 0 ≤ N/2)).mpr
      have e := Real.pow_div_factorial_le_exp L lp.le 6
      rw [show Real.exp L = N/2 from Real.exp_log (by positivity)] at e
      norm_num [Nat.factorial] at e
      have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19) ll 4
      nlinarith only [e,mul_le_mul_of_nonneg_right t (sq_nonneg L),sq_nonneg L]
    let f (x : ℝ) := (Real.log (x/(2*Real.pi))/L)^2/x
    let F (x : ℝ) := (Real.log (x/(2*Real.pi)))^3/(3*L^2)
    have der (x) (hx : x ∈ uIcc 10 b) : HasDerivAt F (f x) x := by
      rw [uIcc_of_le bb] at hx
      have xp : 0 < x := by linarith [hx.1]
      have g := ((hasDerivAt_id' x).div_const (2*Real.pi)).log
        (by positivity : x/(2*Real.pi) ≠ 0)
      unfold F f
      convert (g.pow 3).div_const (3*L^2) using 1
      norm_num
      field_simp
      <;> ring
    have fi : IntervalIntegrable f volume 10 b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le bb]
      intro x hx
      have xp : 0 < x := by linarith [hx.1]
      apply ContinuousAt.continuousWithinAt
      unfold f
      have ne : x/(2*Real.pi) ≠ 0 := by positivity
      fun_prop (disch := positivity)
    have eq := integral_eq_sub_of_hasDerivAt der fi
    rw [integral_of_le bb,setIntegral_congr_set Ioc_ae_eq_Icc] at eq
    change _ * (∫ u in Icc (10:ℝ) b, f u) = _
    rw [eq]
    unfold F
    field_simp
    <;> ring
  refine ⟨form,?_⟩
  intro ε hε
  let l (N : ℝ) := Real.log (N/2)
  let c := Real.log (2*Real.pi)
  let d := Real.log (10/(2*Real.pi))
  have tl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have t : Tendsto (fun N => Real.log (l N) / l N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tl
  let F := fun N => (1/(6*Real.pi))*((1/2-Real.log (l N)/l N-c/l N)^3-(d/l N)^3)
  have tf : Tendsto F atTop (𝓝 (1/(48*Real.pi))) := by
    have a := ((tendsto_const_nhds (x := (1/2:ℝ))).sub t).sub (tl.const_div_atTop c)
    have u := ((a.pow 3).sub ((tl.const_div_atTop d).pow 3)).const_mul (1/(6*Real.pi))
    convert u using 2
    <;> norm_num
    <;> ring
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp tf ε hε)
  refine ⟨max (Real.exp 20) m,le_max_left _ _,?_⟩
  intro N h L b
  obtain ⟨hN,hM⟩ := max_le_iff.mp h
  have np := (Real.exp_pos 20).trans_le hN
  have lp : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 19) (big N hN)
  have logb : Real.log (b/(2*Real.pi)) = L/2-Real.log L-c := by
    unfold b
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) lp.ne',Real.log_sqrt (by positivity)]
  have ff := form N hN
  dsimp only at ff
  rw [ff]
  have e := hm N hM
  rw [Real.dist_eq] at e
  have final : 1/(6*Real.pi)*((Real.log (b/(2*Real.pi)))^3-d^3)/L^3 = F N := by
    rw [logb]
    change _ = (1/(6*Real.pi))*((1/2-Real.log L/L-c/L)^3-(d/L)^3)
    field_simp
    <;> ring
  rw [← final] at e
  exact e.le
