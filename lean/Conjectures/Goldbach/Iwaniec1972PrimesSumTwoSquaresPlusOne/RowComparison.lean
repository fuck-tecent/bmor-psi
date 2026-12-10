import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.WindowGeometry
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.FirstComparison

open Filter Finset Real MeasureTheory
namespace IwaniecShift
open ContinuousMass

private theorem unit_kernel {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    (∫ t in u..v, 1/sqrt (1+t^2)) ≤ v := by
  have hc : Continuous (fun t : ℝ => 1/sqrt (1+t^2)) := continuous_const.div (by fun_prop) (fun x => (sqrt_pos.mpr (by positivity)).ne')
  have H := intervalIntegral.integral_mono_on hv (hc.intervalIntegrable u v)
    (continuous_const.intervalIntegrable u v : IntervalIntegrable (fun _ => (1:ℝ)) volume u v)
    (fun t _ => (div_le_one (sqrt_pos.mpr (by positivity))).mpr
      (le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])))
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at H
  linarith

private theorem major_kernel (h : Row) {a x u v c δ : ℝ} (hc : 0≤c) (hd : 0≤δ)
    (hu0 : 0≤u) (hu : rowStart a x ≤ u) (hv : u≤v) :
    (∫ t in u..v, (c*h.f t+δ)/sqrt (1+t^2)) ≤ c*(h.next a).f x + δ*v := by
  have hcont : Continuous (fun t : ℝ => 1/sqrt (1+t^2)) := continuous_const.div (by fun_prop) (fun x => (sqrt_pos.mpr (by positivity)).ne')
  have he : (∫ t in u..v, (c*h.f t+δ)/sqrt (1+t^2)) =
      c*(∫ t in u..v, h.density t) + δ*(∫ t in u..v, 1/sqrt (1+t^2)) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((h.cont_density.const_mul c).intervalIntegrable ..)
        ((hcont.const_mul δ).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t _
    unfold Row.density radius; ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (kernel_le_next h hu hv) hc)
    (mul_le_mul_of_nonneg_left (unit_kernel hu0 hv) hd)

private theorem degree_bound (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) → terminalRow d b y z*sqrt (1+log y) ≤ B := by
  obtain ⟨B,hB,H⟩ := finite_rows_bound d
  refine ⟨B,hB,?_⟩
  intro b y z hy hz valid
  have hL : 0<1+log y := by linarith [log_nonneg hy]
  have hs := sqrt_pos.mpr hL
  have hW : treeWeight b y z * sqrt (1+log y) ≤ 1 := by
    unfold treeWeight; dsimp only
    rw [div_mul_cancel₀ _ hs.ne']
    cases b with
    | false =>
      apply (div_le_one hL).mpr
      linarith [log_le_log (by exact_mod_cast (show 0<z by omega) : 0<(z:ℝ)) (valid rfl)]
    | true => exact (min_le_left ..).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right (H b y z hy hz valid) hs.le).trans (by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hW hB).trans_eq (mul_one _))

theorem row_comparison_step {c : ℝ} (hc : 0<c) {d : ℕ} (b : Bool) (h : Row)
    (ih : RowApprox c d (!b) h) : RowApprox c (d+1) b (h.next (rowFloor b)) := by
  intro ε hε
  let K : ℝ := 2*(d+3:ℝ)+2
  have hK : 0<K := by dsimp [K]; positivity
  let δ := ε/(2*(sqrt K+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδε : δ * sqrt K ≤ ε/2 := by
    have hh : δ*(2*(sqrt K+1)) = ε := by dsimp [δ]; field_simp
    nlinarith only [hh,hδ.le]
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (ih δ hδ)
  let Y := max 1 Y₀
  have hY := le_max_left (1:ℝ) Y₀
  obtain ⟨C,hC,Q⟩ := scaled_child_windows
  obtain ⟨B,hB,HB⟩ := degree_bound d
  let E := C*K*(c*h.f 0+δ)
  let F := B*sqrt ((1+log Y+log 2)*K)+C*K*B
  have hE : 0≤E := by dsimp [E]; have := h.nonneg 0; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have hGrow : Tendsto (fun y : ℝ => sqrt (1+log y)) atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)
  have hzero : Tendsto (fun y : ℝ => (E+F)/sqrt (1+log y)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hGrow
  filter_upwards [eventually_ge_atTop (1:ℝ),hzero.eventually_lt_const (half_pos hε)] with y hy herr
  intro z hz valid
  let L := 1+log y
  let x := sqrt (L/log z)
  let R := h.next (rowFloor b)
  let live := (nextPrimes b y z).filter (fun (p : ℕ) => 0 < terminalRow d (!b) (y/p) p)
  let good := live.filter (fun (p : ℕ) => Y ≤ y/p)
  let bad := live.filter (fun (p : ℕ) => ¬Y ≤ y/p)
  let f (p : ℕ) := terminalRow d (!b) (y/p) p/((p:ℝ)-1)
  have he : terminalRow (d+1) b y z = (∑ p ∈ good, f p)+(∑ p ∈ bad, f p) := by
    rw [terminalRow_succ]
    change (∑ p ∈ nextPrimes b y z, f p) = _
    rw [sum_filter_add_sum_filter_not]
    symm
    apply sum_filter_of_ne
    intro p hp hn
    apply lt_of_le_of_ne (terminalRow_nonneg ..)
    intro he
    exact hn (by simp [f,←he])
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg hy]
  have hR := R.nonneg x
  have hlive {p : ℕ} (hp : p ∈ live) := (mem_filter.mp hp).1
  have pos {p : ℕ} (hp : p ∈ live) := (mem_filter.mp hp).2
  have hg : (∑ p ∈ good, f p)*sqrt L ≤ c*R.f x + δ*sqrt K + E/sqrt L := by
    by_cases hem : good.Nonempty
    · have hS : good ⊆ nextPrimes b y z := fun p hp => hlive (mem_filter.mp hp).1
      obtain ⟨w⟩ := live_window hy hem hS (fun p hp => pos (mem_filter.mp hp).1)
      have geo := window_geometry hy valid hS w
      have hrow (p : ℕ) (hp : p ∈ good) := mem_filter.mp hp
      have q := Q hy valid hS w (fun t => c*h.f t+δ) ((continuous_const.mul h.cont).add continuous_const)
        (fun s t hst => add_le_add (mul_le_mul_of_nonneg_left (h.anti hst) hc.le) le_rfl)
        (fun t => add_nonneg (mul_nonneg hc.le (h.nonneg t)) hδ.le)
        (fun p hp => hY₀ (y/p) ((le_max_right ..).trans (hrow p hp).2) p
          (child_valid valid (hS hp)).1 (child_valid valid (hS hp)).2.2)
      apply q.trans
      apply add_le_add _ le_rfl
      exact (major_kernel h hc.le hδ.le (sqrt_nonneg _) geo.2.2.2 geo.2.1).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left geo.2.2.1 hδ.le))
    · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty,zero_mul]
      positivity
  have hb : (∑ p ∈ bad, f p)*sqrt L ≤ F/sqrt L := by
    by_cases hem : bad.Nonempty
    · have hS : bad ⊆ nextPrimes b y z := fun p hp => hlive (mem_filter.mp hp).1
      obtain ⟨w⟩ := live_window hy hem hS (fun p hp => pos (mem_filter.mp hp).1)
      have geo := window_geometry hy valid hS w
      let u := sieveCoordinate L w.n
      let v := sieveCoordinate L w.m
      have hv := residual_window hy hY w (le_of_not_ge (mem_filter.mp w.first_mem).2)
      have q := Q hy valid hS w (fun _ => B) continuous_const antitone_const (fun _ => hB)
        (fun p hp => HB (!b) (y/p) p (child_valid valid (hS hp)).2.1
          (child_valid valid (hS hp)).1 (child_valid valid (hS hp)).2.2)
      have heq : (∫ t in u..v, B/sqrt (1+t^2)) = B*(∫ t in u..v, 1/sqrt (1+t^2)) := by
        rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
        intro t _; ring
      change _ ≤ (∫ t in u..v, B/sqrt (1+t^2)) + C*K*B/sqrt L at q
      rw [heq] at q
      exact q.trans ((add_le_add (mul_le_mul_of_nonneg_left ((unit_kernel (sqrt_nonneg _) geo.2.1).trans hv) hB) le_rfl).trans_eq
        (by dsimp [F]; ring))
    · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty,zero_mul]; positivity
  change _ ≤ c*R.f x + ε
  rw [he,add_mul]
  change (E+F)/sqrt L < ε/2 at herr
  rw [add_div] at herr
  linarith only [hg,hb,hδε,herr]

end IwaniecShift
