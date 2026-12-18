import Conjectures.Goldbach.GmxRoughFifthMass.TailInterpolate

/-!
Past 6, take successive unit increments D/6, D/36, ... . The remaining
height at the kth new knot is exactly (D/5)(1/6)^k. Normalize by the
limiting height, retaining the zero extension to negative arguments.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Set Filter Topology

namespace Mesh

def normalizer : ℝ := v 600 + D/5

lemma v600_pos : 0 < v 600 := v_pos (by decide) le_rfl

lemma normalizer_pos : 0 < normalizer :=
  (add_pos v600_pos (div_pos D_pos (by norm_num)))

lemma fiveLimit_eq : (fiveLimit mesh : ℝ) = 5*normalizer := by
  rw [fiveLimit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change 5*v 600 + D = 5*(v 600 + D/5)
  ring

def geometric : Extension where
  extra k := D/5 * (1-(1/6)^k)
  step k := D/6 * (1/6)^k
  start := by ring
  advance k := by rw [pow_succ]; ring
  join := by simpa only [pow_zero, mul_one] using D_join
  decr k := by
    have h := D_pos
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) (by positivity)
  nonneg k := by have h := D_pos; positivity

lemma geometric_level (k : ℕ) :
    geometric.level (600+k) = normalizer - D/5 * (1/6)^k := by
  rw [Extension.level_add]
  change v 600 + D/5*(1-(1/6)^k) = v 600 + D/5 - D/5 * (1/6)^k
  ring

lemma geometric_rate (k : ℕ) :
    geometric.rate (600+k) = D/6 * (1/6)^k := geometric.rate_add k

lemma geometric_node (k : ℕ) :
    geometric.value (6+k) = normalizer - D/5 * (1/6)^k := by
  rw [← node_add, geometric.value_node, geometric_level]

lemma geometric_cell (k : ℕ) {u : ℝ} (hu : u ∈ Icc (6+(k : ℝ)) (6+k+1)) :
    geometric.value u = normalizer - D/5*(1/6)^k + D/6*(1/6)^k * (u-(6+k)) := by
  have hm : u ∈ Icc (node (600+k)) (node (600+k+1)) := by
    rw [Nat.add_assoc, node_add, node_add, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact hu
  rw [geometric.value_cell hm, Extension.line, geometric_level, geometric_rate, node_add]

lemma geometric_lt (u : ℝ) : geometric.value u < normalizer := by
  have h := D_pos
  have hu : u ≤ 6 + (⌈u⌉₊ : ℝ) := by linarith only [Nat.le_ceil u]
  refine (geometric.monotone hu).trans_lt ?_
  rw [geometric_node]
  exact sub_lt_self _ (by positivity)

lemma geometric_limit : Tendsto geometric.value atTop (𝓝 normalizer) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/6) (by norm_num)
  have hk : Tendsto (fun k : ℕ => geometric.value (6+k)) atTop (𝓝 normalizer) := by
    simp only [geometric_node]
    simpa only [mul_zero, sub_zero] using (hpow.const_mul (D/5)).const_sub normalizer
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨k,hk'⟩ := ((tendsto_order.mp hk).1 a ha).exists
    filter_upwards [eventually_ge_atTop (6+(k : ℝ))] with u hu
    exact hk'.trans_le (geometric.monotone hu)
  · exact Eventually.of_forall fun u => (geometric_lt u).trans hb

end Mesh
open Mesh

/-- A normalized lower bound for the distribution functions. -/
def F (u : ℝ) : ℝ := geometric.value u / normalizer

theorem F_eq_interpolation {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 6) :
    F u = interpolation u / normalizer := by
  rw [F, geometric.agree hu]

theorem F_grid {i : ℕ} (hi : i ≤ 600) :
    F ((i : ℝ)/100) = v i / normalizer := by
  rw [F, geometric.value_grid hi]

theorem F_tail (k : ℕ) :
    F (6+k) = (normalizer - D/5 * (1/6)^k) / normalizer := by
  rw [F, geometric_node]

theorem F_tail_cell (k : ℕ) {u : ℝ} (hu : u ∈ Icc (6+(k : ℝ)) (6+k+1)) :
    F u = (normalizer - D/5*(1/6)^k + D/6*(1/6)^k * (u-(6+k))) / normalizer := by
  rw [F, geometric_cell k hu]

theorem F_of_nonpos {u : ℝ} (hu : u ≤ 0) : F u = 0 := by
  rw [F, geometric.value_of_nonpos hu, zero_div]

@[simp] theorem F_zero : F 0 = 0 := F_of_nonpos le_rfl

theorem F_initial {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : F u = 10^18*u / normalizer := by
  rw [F, geometric.value_initial hu]

theorem F_mono : Monotone F :=
  fun _ _ h => div_le_div_of_nonneg_right (geometric.monotone h) normalizer_pos.le

theorem F_nonneg (u : ℝ) : 0 ≤ F u :=
  div_nonneg (geometric.value_nonneg _) normalizer_pos.le

theorem F_pos {u : ℝ} (hu : 0 < u) : 0 < F u := by
  have hp : 0 < min u 1 := lt_min hu one_pos
  refine lt_of_lt_of_le ?_ (F_mono (min_le_left u 1))
  rw [F_initial ⟨hp.le, min_le_right _ _⟩]
  exact div_pos (by positivity) normalizer_pos

theorem F_lt_one (u : ℝ) : F u < 1 := (div_lt_one normalizer_pos).mpr (geometric_lt _)

theorem F_le_one (u : ℝ) : F u ≤ 1 := (F_lt_one u).le

theorem F_concave : ConcaveOn ℝ (Ici 0) F := by
  have h := geometric.concave.smul (inv_nonneg.mpr normalizer_pos.le)
  refine h.congr (fun u _ => ?_)
  dsimp only
  rw [smul_eq_mul, F, div_eq_mul_inv, mul_comm]

theorem F_concave_pos : ConcaveOn ℝ (Ioi 0) F :=
  F_concave.subset Ioi_subset_Ici_self (convex_Ioi _)

theorem F_continuous : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_ge 0 u with hu|hu
  · exact (F_concave_pos.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hu)
  · have h : Continuous (fun x : ℝ => 10^18 * max x 0 / normalizer) := by fun_prop
    apply h.continuousAt.congr
    filter_upwards [Iio_mem_nhds (show u < 1 by linarith)] with x hx
    rcases le_total x 0 with h0|h0
    · rw [max_eq_right h0, mul_zero, zero_div, F_of_nonpos h0]
    · rw [max_eq_left h0, F_initial ⟨h0,(mem_Iio.mp hx).le⟩]

theorem limit_normalized : Tendsto F atTop (𝓝 1) := by
  have h := geometric_limit.div_const normalizer
  rw [div_self normalizer_pos.ne'] at h
  exact h

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
