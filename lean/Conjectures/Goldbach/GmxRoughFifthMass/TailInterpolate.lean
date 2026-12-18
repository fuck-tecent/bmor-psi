import Conjectures.Goldbach.GmxRoughFifthMass.TailMesh

/-!
Interpolation of the certified ordinates. All heights in this file retain
the integer scale of the mesh. The knots have spacing 1/100 up to 6 and
spacing 1 thereafter. For any admissible continuation, adjacent lines
meet at their common knot. Decreasing slopes make each such line an
upper support everywhere on the nonnegative half-line.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Set

namespace Mesh

def v (i : ℕ) : ℝ := get mesh i
def D : ℝ := delta mesh
def meshSlope (i : ℕ) : ℝ := 100 * (v (i+1) - v i)

private lemma shape_bounds :
    delta mesh ≤ 600*(get mesh 600-get mesh 599) ∧ 0 < delta mesh := by
  have h := checked.1
  simp only [shape, Bool.and_eq_true, decide_eq_true_iff] at h
  exact h.1.1.2

lemma v_initial {i : ℕ} (hi : i ≤ 100) : v i = i * 10^16 := by
  have h := checked.1
  simp only [shape, Bool.and_eq_true] at h
  have he : get mesh i = i * 10^16 :=
    of_decide_eq_true (List.all_eq_true.mp h.1.2 i (List.mem_range.mpr (by omega)))
  rw [v, he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma v_zero : v 0 = 0 := by rw [v_initial (by decide), Nat.cast_zero, zero_mul]

lemma v_lt_succ {i : ℕ} (hi : i < 600) : v i < v (i+1) := by
  rcases lt_or_ge i 100 with h|h
  · rw [v_initial h.le, v_initial h, Nat.cast_succ]
    linarith
  · exact Nat.cast_lt.mpr (mesh_step h hi).1

lemma v_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 600) : v i ≤ v j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (v_lt_succ hj).le

lemma v_pos {i : ℕ} (h : 0 < i) (hi : i ≤ 600) : 0 < v i :=
  (show 0 < v 1 by rw [← v_zero]; exact v_lt_succ (by decide)).trans_le (v_mono h hi)

lemma meshSlope_pos {i : ℕ} (hi : i < 600) : 0 < meshSlope i :=
  mul_pos (by norm_num) (sub_pos.mpr (v_lt_succ hi))

lemma meshSlope_initial {i : ℕ} (h : i < 100) : meshSlope i = 10^18 := by
  rw [meshSlope, v_initial h, v_initial h.le, Nat.cast_succ]
  ring

lemma meshSlope_succ {i : ℕ} (hi : i+1 < 600) : meshSlope (i+1) ≤ meshSlope i := by
  rcases lt_or_ge (i+1) 100 with h|h
  · rw [meshSlope_initial h, meshSlope_initial (by omega)]
  · have hc := (mesh_step h hi).2.1
    rw [Nat.add_sub_cancel] at hc
    have hc' : v (i+1+1) + v i ≤ 2*v (i+1) := by
      unfold v
      exact_mod_cast hc
    unfold meshSlope
    linarith only [hc']

lemma mesh_delay {i : ℕ} (hl : 100 ≤ i) (hu : i < 600) :
    v i - meshSlope i * ((i : ℝ)/100) ≤ v (i-100) := by
  obtain ⟨h,_,hd⟩ := mesh_step hl hu
  have hc : v i ≤ v (i-100) + i * (v (i+1) - v i) := by
    have hr := (Nat.cast_le (α := ℝ)).mpr hd
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.le] at hr
    exact hr
  unfold meshSlope
  linarith only [hc]

lemma D_pos : 0 < D := Nat.cast_pos.mpr shape_bounds.2

lemma D_eq : D = v 600 - v 500 := by
  have h : get mesh 500 ≤ get mesh 600 :=
    (Nat.cast_le (α := ℝ)).mp (v_mono (by decide : 500 ≤ 600) le_rfl)
  exact Nat.cast_sub h

lemma D_join : D/6 ≤ meshSlope 599 := by
  have h := (Nat.cast_le (α := ℝ)).mpr shape_bounds.1
  have hk : get mesh 599 < get mesh 600 := (mesh_step (by decide : 100 ≤ 599) (by decide)).1
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk.le] at h
  change D ≤ 600*(v 600-v 599) at h
  change D/6 ≤ 100*(v 600-v 599)
  linarith only [h]

/-- A common indexing of the finite mesh and the subsequent unit cells. -/
def node (i : ℕ) : ℝ := if i < 600 then (i : ℝ)/100 else 6 + ((i-600 : ℕ) : ℝ)

def cell (u : ℝ) : ℕ := if u < 6 then ⌊100*u⌋₊ else 600 + ⌊u-6⌋₊

lemma node_add (k : ℕ) : node (600+k) = 6 + k := by
  rw [node, ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma node_of_le {i : ℕ} (hi : i ≤ 600) : node i = (i : ℝ)/100 := by
  rcases hi.eq_or_lt with rfl|h
  · norm_num [node]
  · rw [node, ite_eq_left h]

lemma node_zero : node 0 = 0 := by norm_num [node]

lemma node_strictMono : StrictMono node := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i 600 with h|h
  · rw [node_of_le h.le, node_of_le h, Nat.cast_succ]
    linarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, node_add, node_add]
    push_cast
    linarith

lemma node_nonneg (i : ℕ) : 0 ≤ node i :=
  node_zero ▸ node_strictMono.monotone (Nat.zero_le i)

lemma cell_mem {u : ℝ} (hu : 0 ≤ u) : u ∈ Icc (node (cell u)) (node (cell u + 1)) := by
  rw [cell, mem_Icc]
  split
  · next h =>
    have hx : 0 ≤ 100*u := by positivity
    have hi : ⌊100*u⌋₊ < 600 := (Nat.floor_lt hx).mpr (by push_cast; linarith)
    rw [node_of_le hi.le, node_of_le hi, Nat.cast_succ]
    constructor
    · linarith only [Nat.floor_le hx]
    · linarith only [Nat.lt_floor_add_one (100*u)]
  · next h =>
    rw [Nat.add_assoc, node_add, node_add, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [Nat.floor_le (show 0 ≤ u-6 by linarith)]
    · linarith only [Nat.lt_floor_add_one (u-6)]

/-- An extension specifies only the additional height after 6 and the
slope in each subsequent unit cell. -/
structure Extension where
  extra : ℕ → ℝ
  step : ℕ → ℝ
  start : extra 0 = 0
  advance : ∀ k, extra (k+1) = extra k + step k
  join : step 0 ≤ meshSlope 599
  decr : ∀ k, step (k+1) ≤ step k
  nonneg : ∀ k, 0 ≤ step k

namespace Extension

variable (e : Extension)

def level (i : ℕ) : ℝ := if i < 600 then v i else v 600 + e.extra (i-600)

def rate (i : ℕ) : ℝ := if i < 600 then meshSlope i else e.step (i-600)

def line (i : ℕ) (u : ℝ) : ℝ := e.level i + e.rate i * (u - node i)

def value (u : ℝ) : ℝ := if u < 0 then 0 else e.line (cell u) u

lemma level_add (k : ℕ) : e.level (600+k) = v 600 + e.extra k := by
  rw [level, ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma level_of_le {i : ℕ} (hi : i ≤ 600) : e.level i = v i := by
  rcases hi.eq_or_lt with rfl|h
  · rw [level, ite_eq_right (by decide), Nat.sub_self, e.start, add_zero]
  · rw [level, ite_eq_left h]

lemma rate_add (k : ℕ) : e.rate (600+k) = e.step k := by
  rw [rate, ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma rate_of_lt {i : ℕ} (hi : i < 600) : e.rate i = meshSlope i :=
  ite_eq_left hi

lemma rate_nonneg (i : ℕ) : 0 ≤ e.rate i := by
  rw [rate]
  split
  · exact (meshSlope_pos ‹_›).le
  · exact e.nonneg _

lemma rate_antitone : Antitone e.rate := by
  apply antitone_nat_of_succ_le
  intro i
  rcases lt_or_ge i 600 with h|h
  · rw [e.rate_of_lt h]
    rcases lt_or_eq_of_le (show i+1 ≤ 600 from h) with h'|h'
    · rw [e.rate_of_lt h']
      exact meshSlope_succ h'
    · have : i = 599 := by omega
      subst i
      exact e.join
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, rate_add, rate_add]
    exact e.decr k

lemma line_left (i : ℕ) : e.line i (node i) = e.level i := by
  rw [line, sub_self, mul_zero, add_zero]

lemma line_right (i : ℕ) : e.line i (node (i+1)) = e.level (i+1) := by
  rw [line]
  rcases lt_or_ge i 600 with h|h
  · rw [e.level_of_le h.le, e.level_of_le h, e.rate_of_lt h, node_of_le h,
      node_of_le h.le, Nat.cast_succ, meshSlope]
    ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, e.level_add, e.level_add, e.rate_add, node_add, node_add,
      e.advance, Nat.cast_add, Nat.cast_one]
    ring

lemma line_diff (i : ℕ) (u : ℝ) :
    e.line (i+1) u - e.line i u = (e.rate (i+1) - e.rate i) * (u - node (i+1)) := by
  have h := e.line_right i
  unfold line at *
  linear_combination -h

private lemma line_le_of_left {i j : ℕ} (h : i ≤ j) {u : ℝ} (hu : u ≤ node (i+1)) :
    e.line i u ≤ e.line j u := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [e.line_diff]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (e.rate_antitone (Nat.le_succ _)))
      (sub_nonpos.mpr (hu.trans (node_strictMono.monotone (Nat.succ_le_succ hij))))

private lemma line_le_of_right {i j : ℕ} (h : i ≤ j) {u : ℝ} (hu : node j ≤ u) :
    e.line j u ≤ e.line i u := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hnode := node_strictMono.monotone (Nat.le_succ j)
    refine le_trans (sub_nonpos.mp ?_) (ih (hnode.trans hu))
    rw [e.line_diff]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (e.rate_antitone (Nat.le_succ _)))
      (sub_nonneg.mpr hu)

/-- A line on its own closed cell is the lowest of all the lines. -/
lemma support {i : ℕ} {u : ℝ} (hu : u ∈ Icc (node i) (node (i+1))) (j : ℕ) :
    e.line i u ≤ e.line j u := by
  rcases le_total i j with h|h
  · exact e.line_le_of_left h hu.2
  · exact e.line_le_of_right h hu.1

lemma value_le_line {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : e.value u ≤ e.line j u := by
  rw [value, ite_eq_right hu.not_gt]
  exact e.support (cell_mem hu) j

/-- Both endpoints are included. The formula applies whichever of the
two neighboring cells was used by the floor function. -/
lemma value_cell {i : ℕ} {u : ℝ} (hu : u ∈ Icc (node i) (node (i+1))) :
    e.value u = e.line i u := by
  have h := (node_nonneg i).trans hu.1
  refine le_antisymm (e.value_le_line h i) ?_
  rw [value, ite_eq_right h.not_gt]
  exact e.support hu _

lemma value_node (i : ℕ) : e.value (node i) = e.level i := by
  rw [e.value_cell (i := i) ⟨le_rfl, node_strictMono.monotone (Nat.le_succ _)⟩,
    e.line_left]

lemma value_zero : e.value 0 = 0 := by
  rw [← node_zero, e.value_node, e.level_of_le (by decide), v_zero, node_zero]

lemma value_of_nonpos {u : ℝ} (hu : u ≤ 0) : e.value u = 0 := by
  rcases hu.eq_or_lt with rfl|h
  · exact e.value_zero
  · rw [value, ite_eq_left h]

lemma increasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : e.value x ≤ e.value y := by
  have hy := hx.trans h
  rw [e.value_cell (cell_mem hy)]
  exact (e.value_le_line hx _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (e.rate_nonneg _)))

lemma value_nonneg (u : ℝ) : 0 ≤ e.value u := by
  rcases le_total u 0 with h|h
  · exact (e.value_of_nonpos h).symm.le
  · exact e.value_zero.symm.le.trans (e.increasing le_rfl h)

lemma monotone : Monotone e.value := by
  intro x y h
  rcases le_total x 0 with hx|hx
  · rw [e.value_of_nonpos hx]
    exact e.value_nonneg _
  · exact e.increasing hx h

theorem concave : ConcaveOn ℝ (Ici 0) e.value := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hz : 0 ≤ a*x+b*y := by positivity
  let i := cell (a*x+b*y)
  rw [e.value_cell (cell_mem hz)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (e.value_le_line hx i) ha)
    (mul_le_mul_of_nonneg_left (e.value_le_line hy i) hb)).trans ?_
  change a * e.line i x + b * e.line i y ≤ e.line i (a*x+b*y)
  apply le_of_eq
  unfold line
  linear_combination (e.level i - e.rate i * node i) * hab

lemma value_grid {i : ℕ} (hi : i ≤ 600) :
    e.value ((i : ℝ)/100) = v i := by
  rw [← node_of_le hi, e.value_node, e.level_of_le hi]

lemma value_mesh_cell {i : ℕ} (hi : i < 600) {u : ℝ}
    (hu : u ∈ Icc ((i : ℝ)/100) (((i : ℝ)+1)/100)) :
    e.value u = v i + meshSlope i * (u - (i : ℝ)/100) := by
  have h : u ∈ Icc (node i) (node (i+1)) := by
    rw [node_of_le hi.le, node_of_le hi, Nat.cast_succ]
    exact hu
  rw [e.value_cell h, line, e.level_of_le hi.le, e.rate_of_lt hi, node_of_le hi.le]

lemma value_initial {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : e.value u = 10^18*u := by
  rcases hu.2.eq_or_lt with h|h
  · rw [h]
    have he := e.value_grid (by decide : 100 ≤ 600)
    rw [v_initial le_rfl] at he
    norm_num at he ⊢
    exact he
  · have h0 : 0 ≤ 100*u := mul_nonneg (by norm_num) hu.1
    have hi : ⌊100*u⌋₊ < 100 := (Nat.floor_lt h0).mpr (by push_cast; linarith)
    have hm : u ∈ Icc ((⌊100*u⌋₊ : ℝ)/100) (((⌊100*u⌋₊ : ℝ)+1)/100) :=
      ⟨by linarith only [Nat.floor_le h0], by linarith only [Nat.lt_floor_add_one (100*u)]⟩
    rw [e.value_mesh_cell (by omega : ⌊100*u⌋₊ < 600) hm, meshSlope_initial hi,
      v_initial hi.le]
    ring

end Extension

def flat : Extension where
  extra _ := 0
  step _ := 0
  start := rfl
  advance _ := (add_zero _).symm
  join := (meshSlope_pos (by decide)).le
  decr _ := le_rfl
  nonneg _ := le_rfl

end Mesh
open Mesh

/-- Piecewise affine interpolation on [0,6], extended constantly on the right. -/
def interpolation : ℝ → ℝ := flat.value

theorem interpolation_concave : ConcaveOn ℝ (Icc 0 6) interpolation :=
  flat.concave.subset Icc_subset_Ici_self (convex_Icc _ _)

theorem interpolation_cell {i : ℕ} (hi : i < 600) {u : ℝ}
    (hu : u ∈ Icc ((i : ℝ)/100) (((i : ℝ)+1)/100)) :
    interpolation u = v i + meshSlope i * (u - (i : ℝ)/100) :=
  flat.value_mesh_cell hi hu

lemma Mesh.Extension.agree (e : Extension) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 6) :
    e.value u = interpolation u := by
  rcases hu.2.eq_or_lt with h|h
  · have he : (6 : ℝ) = node 600 := by norm_num [node]
    rw [h, he, interpolation, e.value_node, flat.value_node, e.level_of_le le_rfl,
      flat.level_of_le le_rfl]
  · have h0 : 0 ≤ 100*u := mul_nonneg (by norm_num) hu.1
    have hi : ⌊100*u⌋₊ < 600 := (Nat.floor_lt h0).mpr (by push_cast; linarith)
    have hm : u ∈ Icc ((⌊100*u⌋₊ : ℝ)/100) (((⌊100*u⌋₊ : ℝ)+1)/100) :=
      ⟨by linarith only [Nat.floor_le h0], by linarith only [Nat.lt_floor_add_one (100*u)]⟩
    rw [e.value_mesh_cell hi hm, interpolation_cell hi hm]

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
