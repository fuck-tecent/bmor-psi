import Conjectures.Goldbach.GmxRoughFifthMass.TailContinue
import Conjectures.Goldbach.GmxRoughFifthMass.TailMesh

/-!
The excess of the reciprocal distribution above one. The first interval
has width 1/200, followed by 531 intervals of width 1/100. The unit
intervals to the right of 6 are bounded by a summable geometric series.
All three contributions are compared with the entries of Mesh.fractions.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Set MeasureTheory Filter Topology Mesh

def excess (u : ℝ) : ℝ := 1 / F u - 1

theorem excess_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ excess u :=
  sub_nonneg.mpr ((one_le_div (F_pos hu)).mpr (F_le_one u))

theorem excess_antitone : AntitoneOn excess (Ioi 0) :=
  fun _ hx _ _ h => sub_le_sub (one_div_le_one_div_of_le (F_pos hx) (F_mono h)) le_rfl

theorem excess_continuous : ContinuousOn excess (Ioi 0) :=
  (continuousOn_const.div F_continuous.continuousOn
    (fun _ hx => (F_pos hx).ne')).sub continuousOn_const

theorem excess_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable excess volume a b :=
  (excess_continuous.mono (show uIcc a b ⊆ Ioi (0 : ℝ) from
    fun _ hx => (lt_min ha hb).trans_le hx.1)).intervalIntegrable

theorem excess_left_rectangle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, excess u) ≤ (b-a)*excess a := by
  have h := intervalIntegral.integral_mono_on hab (excess_interval ha (ha.trans_le hab))
    (intervalIntegrable_const (c := excess a))
    (fun _ hu => excess_antitone ha (ha.trans_le hu.1) hu.1)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

theorem excess_right_rectangle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*excess b ≤ ∫ u in a..b, excess u := by
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := excess b))
    (excess_interval ha (ha.trans_le hab))
    (fun _ hu => excess_antitone (ha.trans_le hu.1) (ha.trans_le hab) hu.2)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

namespace Mesh

private def firstArea : ℝ :=
  let b := 5*(get mesh 68+get mesh 69)
  ((2*fiveLimit mesh-b : ℕ) : ℝ) / ((200*b : ℕ) : ℝ)

private def cellArea (i : ℕ) : ℝ :=
  ((fiveLimit mesh-5*get mesh i : ℕ) : ℝ) / ((500*get mesh i : ℕ) : ℝ)

private lemma areas_eq :
    sumRat (fractions mesh) = firstArea + 6*D/(25*v 600) +
      ∑ i ∈ Finset.range 531, cellArea (69+i) := by
  simp only [sumRat, fractions, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have h : ((6*delta mesh : ℕ) : ℝ) / ((25*get mesh 600 : ℕ) : ℝ) =
      6*D/(25*v 600) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    rfl
  rw [h]
  rfl

/-- Subtraction on naturals can only increase the rectangle estimate. -/
private lemma area_le {u : ℝ} {w b : ℕ} (k : ℕ) (hb : 0 < (b : ℝ))
    (h : 1 / F u = (w : ℝ) / b) :
    (1/(k : ℝ))*excess u ≤ ((w-b : ℕ) : ℝ) / ((k*b : ℕ) : ℝ) := by
  have hsub : (w : ℝ) - b ≤ ((w-b : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show w ≤ w-b+b by omega)
  rw [excess, h, Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hsub (by positivity : 0 ≤ (k : ℝ)*b))
  rw [div_mul_eq_div_div_swap, sub_div, div_self hb.ne']
  ring

private lemma first_rectangle :
    (∫ u in (685/1000 : ℝ)..69/100, excess u) ≤ firstArea := by
  refine (excess_left_rectangle (by norm_num) (by norm_num)).trans ?_
  rw [show (69/100 : ℝ) - 685/1000 = 1/((200 : ℕ) : ℝ) by norm_num]
  apply area_le (w := 2*fiveLimit mesh) (b := 5*(get mesh 68+get mesh 69))
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    change 0 < 5*(v 68 + v 69)
    have hp := v_pos (by decide : 0 < 68) (by decide)
    have hq := v_pos (by decide : 0 < 69) (by decide)
    positivity
  · rw [F_initial (by norm_num : (685/1000 : ℝ) ∈ Icc 0 1), one_div_div, Nat.cast_mul,
      fiveLimit_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]
    change normalizer / (10^18*(685/1000)) = 2*(5*normalizer)/(5*(v 68+v 69))
    rw [v_initial (by decide : 68 ≤ 100), v_initial (by decide : 69 ≤ 100)]
    push_cast
    ring

private lemma grid_rectangle {i : ℕ} (hp : 0 < i) (hi : i < 600) :
    (∫ u in (i : ℝ)/100..((i : ℝ)+1)/100, excess u) ≤ cellArea i := by
  have hb : 0 < ((5*get mesh i : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_pos (by norm_num) (v_pos hp hi.le)
  have he : 1 / F ((i : ℝ)/100) = (fiveLimit mesh : ℝ) / ((5*get mesh i : ℕ) : ℝ) := by
    rw [F_grid hi.le, one_div_div, fiveLimit_eq, Nat.cast_mul, Nat.cast_ofNat]
    change normalizer / v i = 5*normalizer / (5*v i)
    ring
  have hr := area_le 100 hb he
  rw [show 100*(5*get mesh i) = 500*get mesh i by ring] at hr
  refine (excess_left_rectangle (by positivity) (by linarith)).trans ?_
  rw [show ((i : ℝ)+1)/100-i/100 = 1/((100 : ℕ) : ℝ) by push_cast; ring]
  exact hr

private lemma grid_integral :
    (∫ u in (69/100 : ℝ)..6, excess u) ≤
      ∑ i ∈ Finset.range 531, cellArea (69+i) := by
  let x (i : ℕ) : ℝ := ((69+i : ℕ) : ℝ)/100
  have hx (i : ℕ) : 0 < x i := by unfold x; positivity
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := 531) (a := x)
    (fun k _ => excess_interval (hx k) (hx (k+1)))
  rw [show x 0 = 69/100 by norm_num [x], show x 531 = 6 by norm_num [x]] at h
  rw [← h]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold x
  rw [← Nat.add_assoc, Nat.cast_add (69+i), Nat.cast_one]
  exact grid_rectangle (by omega) (by omega)

/-- In the reciprocal the denominator is bounded below by the height
already attained at 6. -/
lemma excess_tail_le (k : ℕ) : excess (6+k) ≤ D/(5*v 600) * (1/6)^k := by
  have h6 : geometric.value 6 = v 600 := by
    have h := geometric.value_grid (by decide : 600 ≤ 600)
    norm_num at h
    exact h
  have hle : v 600 ≤ geometric.value (6+k) := by
    rw [← h6]
    exact geometric.monotone (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hp := v600_pos.trans_le hle
  calc
    _ = (normalizer - geometric.value (6+k)) / geometric.value (6+k) := by
      rw [excess, F, one_div_div, sub_div, div_self hp.ne']
    _ = (D/5 * (1/6)^k) / geometric.value (6+k) := by
      rw [geometric_node, sub_sub_cancel]
    _ ≤ (D/5 * (1/6)^k) / v 600 :=
      div_le_div_of_nonneg_left (by have h := D_pos; positivity) v600_pos hle
    _ = _ := by ring

theorem geometric_sum :
    HasSum (fun k : ℕ => D/(5*v 600) * (1/6)^k) (6*D/(25*v 600)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/6)
    (by norm_num)).mul_left (D/(5*v 600))
  rwa [show D/(5*v 600) * (1-(1/6 : ℝ))⁻¹ = 6*D/(25*v 600) by ring] at h

lemma tail_integral (n : ℕ) : (∫ u in (6 : ℝ)..6+n, excess u) ≤ 6*D/(25*v 600) := by
  let x (i : ℕ) : ℝ := 6+i
  have hx (i : ℕ) : 0 < x i := by unfold x; positivity
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := x)
    (fun k _ => excess_interval (hx k) (hx (k+1)))
  rw [show x 0 = 6 by simp [x]] at h
  have hs := geometric_sum.summable.sum_le_tsum (Finset.range n) (fun i _ => by
    have hD := D_pos
    have hv := v600_pos
    positivity)
  rw [geometric_sum.tsum_eq] at hs
  change (∫ u in (6 : ℝ)..x n, excess u) ≤ _
  rw [← h]
  refine le_trans (Finset.sum_le_sum ?_) hs
  intro i _
  have he : x (i+1) = x i + 1 := by simp [x, add_assoc]
  refine (excess_left_rectangle (hx i) (by rw [he]; linarith)).trans ?_
  rw [he, add_sub_cancel_left, one_mul]
  exact excess_tail_le i

/-- Bounds along a sequence of intervals exhausting the positive tail. -/
theorem partial_integral (n : ℕ) :
    (∫ u in (685/1000 : ℝ)..6+n, excess u) ≤ sumRat (fractions mesh) := by
  have h0 : 0 < (685/1000 : ℝ) := by norm_num
  have h1 : 0 < (69/100 : ℝ) := by norm_num
  have h6 : 0 < (6 : ℝ) := by norm_num
  have hn : 0 < 6 + (n : ℝ) := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (excess_interval h0 h6) (excess_interval h6 hn),
    ← intervalIntegral.integral_add_adjacent_intervals
      (excess_interval h0 h1) (excess_interval h1 h6), areas_eq]
  exact (add_le_add (add_le_add first_rectangle grid_integral) (tail_integral n)).trans
    (le_of_eq (add_right_comm _ _ _))

private lemma endpoints_tendsto : Tendsto (fun k : ℕ => 6+(k : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun k => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6))
    tendsto_natCast_atTop_atTop

end Mesh

theorem integrable_excess : IntegrableOn excess (Ioi (685/1000 : ℝ)) := by
  have h0 : 0 < (685/1000 : ℝ) := by norm_num
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun i : ℕ => 6+(i : ℝ))
    (l := atTop) (sumRat (fractions mesh)) _
    (fun i => (excess_interval h0 (show 0 < 6 + (i : ℝ) by positivity)).1)
    endpoints_tendsto (Eventually.of_forall (fun i => ?_))
  refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) (partial_integral i)
  intro u hu
  rw [uIcc_of_le (by have h := Nat.cast_nonneg (α := ℝ) i; linarith :
    (685/1000 : ℝ) ≤ 6+i)] at hu
  exact Real.norm_of_nonneg (excess_nonneg (h0.trans_le hu.1))

theorem integral_excess_le_rectangles :
    (∫ u in Ioi (685/1000 : ℝ), excess u) ≤ sumRat (fractions mesh) :=
  le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ integrable_excess
    endpoints_tendsto) (Eventually.of_forall partial_integral)

/-- Total reciprocal excess on the infinite tail. -/
theorem integral_excess :
    (∫ u in Ioi (685/1000 : ℝ), (1/F u - 1)) ≤ 756/1000 :=
  integral_excess_le_rectangles.trans rectangle_bound

theorem integral_excess_Ici :
    (∫ u in Ici (685/1000 : ℝ), excess u) ≤ 756/1000 := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_excess

/-- The form needed after reversing the two endpoints in a prime cell. -/
theorem integral_excess_between {a b : ℝ} (ha : 685/1000 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, excess u) ≤ 756/1000 := by
  rw [intervalIntegral.integral_of_le hab]
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (685/1000 : ℝ))] excess :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx =>
      excess_nonneg (lt_trans (by norm_num : (0 : ℝ) < 685/1000) hx)
  exact (setIntegral_mono_set (s := Ioc a b) integrable_excess hp
    (Eventually.of_forall fun _ hx => ha.trans_lt hx.1)).trans integral_excess

/-- A primitive with a fixed base point for telescoping over adjacent
cells, after passing to reciprocal coordinates. -/
def excessIntegral (u : ℝ) := ∫ x in (685/1000 : ℝ)..u, excess x

theorem excessIntegral_bounds {u : ℝ} (hu : 685/1000 ≤ u) :
    0 ≤ excessIntegral u ∧ excessIntegral u ≤ 756/1000 :=
  ⟨intervalIntegral.integral_nonneg hu (fun _ hx =>
    excess_nonneg (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 685/1000) hx.1)),
    integral_excess_between le_rfl hu⟩

theorem excessIntegral_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    excessIntegral b - excessIntegral a = ∫ u in a..b, excess u :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (excess_interval (by norm_num : (0 : ℝ) < 685/1000) ha) (excess_interval ha hb)).symm

/-- Under u = (H/t - 1)/2 a left endpoint in t becomes a right
endpoint in u. The exact mass factor is the difference of the two
reciprocals, so the bound needs no integral substitution theorem. -/
theorem scaled_excess_rectangle {C H a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hab : a ≤ b) (hb : b < H) :
    C*(b-a)/(a*b) * excess ((H/a-1)/2) ≤
      (2*C/H) * (excessIntegral ((H/a-1)/2) - excessIntegral ((H/b-1)/2)) := by
  have hb0 := ha.trans_le hab
  have hH := hb0.trans hb
  have hlo : 0 < (H/b-1)/2 := half_pos (sub_pos.mpr ((one_lt_div hb0).mpr hb))
  have hle : (H/b-1)/2 ≤ (H/a-1)/2 :=
    div_le_div_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_left hH.le ha hab) le_rfl) (by norm_num)
  rw [excessIntegral_sub hlo (hlo.trans_le hle)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (excess_right_rectangle hlo hle) (by positivity : 0 ≤ 2*C/H))
  field_simp
  ring

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
