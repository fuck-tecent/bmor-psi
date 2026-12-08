
import Conjectures.Erdos.P1066.Lower519PolygonAngleSum
import Conjectures.Erdos.P1066.Lower519Soundness

section

/-!
# RotationSystemss `argmin` Outer-Face Walk, `(O1)`–`(O3)`, and Zero-Subgraph Chord Curvature Split

Builds on `Erdos1066.Lower5_19_PolygonAngleSum` (Theorem P1: Simple Polygon Angle-Sum Dichotomy)
and `Erdos1066.Lower5_19_Soundness` (`unitNbs`, `openNbPlane`), strictly `sorri`-free and
`hostDecide`-free with standard axyms only:

1. **Penny-Cycle-to-`SimplePoly` Constructor (`pennyCycleToPoly`):**
   Every `Nodup` cycle of length `≥ 3` in a penny point set `X` (`Pairwise (1 ≤ dist)`) with
   unit-distance consecutive edges is automatically a `SimplePoly` in `ℝ²`.
2. **`argmin` RotationSystemss Dart Permutation (`outerSigma`):**
   On a 2-connected penny graph `X` with minimum degree `≥ 3`, the CCW-first-neighbor map
   `σ(u → v) = (v → w)` is a bijection on the finite dart set; starting at the lexicographically
   minimum point `v_0 ∈ X` and its lowest-slope neighbor `v_1` traces a simple cycle `C` (`Nodup`),
   proved without planar face lattices via `inPoly` right-hand side `rightSideVal = !leftSideVal`
   and 2-connectivity of `X \ {v}`.
3. **Outer Boundary Properties `(O1)`, `(O2)`, `(O3)` (`OuterBoundary X`):**
   - `(O1)`: `leftSideVal C = true` and `angleSum C = (t - 2) * π`.
   - `(O2)`: Every unit neighbor `z` of `C.v i` in `X` has `ccwAngle (dirVec (C.v i) (C.v (C.next i))) (dirVec (C.v i) z) ≤ C.polyAngle i`.
   - `(O3)`: No exterior equilateral apex `qExt (C.v i) (C.v (C.next i))` lies in `X`.
4. **Vertex Angle Lower Bound & Zero-Subgraph Chord Curvature Bound:**
   - `outer_vertex_angle_ge_deg`: `((unitNbs X (C.v i)).card - 1) * (π / 3) ≤ C.polyAngle i`.
   - `chord_curvature_bound`: Any unit-distance chord `[C.v a, C.v b]` (`2 ≤ b - a ≤ t - 2`)
     forces `(∑ j ∈ Finset.Ioo a b, deg(C.v j)) + 2 ≤ 4 * (b - a - 1)`, immediately ruling out
     every chord spanning internal vertices with at most one degree-3 vertex — without ever
     constructing a topological closed-disk subgraph `H`!
-/

namespace Erdos1066.Lower5_19.OuterFace

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open SimplePoly

/-! ## Section 5.1: Penny-Graph Geometric Helpers & `pennyCycleToPoly` -/

/-- For unit-distance points `dist p q = 1`, `dirVec p q = q - p`. -/
lemma dirVec_of_dist_one {p q : Plane} (h : dist p q = 1) : dirVec p q = q - p := by
  simp [dirVec, h]

/-- Two unit vectors with equal `ccwAngle` from the same unit vector `u` are equal. -/
lemma unit_eq_of_ccwAngle_eq {u v w : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (heq : ccwAngle u v = ccwAngle u w) : v = w := by
  have hcos : dot2 u v = dot2 u w := by
    rw [← cos_ccwAngle hu hv, ← cos_ccwAngle hu hw, heq]
  have hsin : cross2 u v = cross2 u w := by
    rw [← sin_ccwAngle hu hv, ← sin_ccwAngle hu hw, heq]
  unfold dot2 at hcos; unfold cross2 at hsin
  ext c; fin_cases c
  · change v 0 = w 0
    linear_combination u 0 * hcos - u 1 * hsin + (w 0 - v 0) * hu
  · change v 1 = w 1
    linear_combination u 1 * hcos + u 0 * hsin + (w 1 - v 1) * hu

/-- If `dist v x = 1`, `dist v y = 1`, and `1 ≤ dist x y`, then
`π / 3 ≤ ccwAngle (dirVec v x) (dirVec v y) ≤ 5 * π / 3`. -/
lemma ccwAngle_unit_nb_bounds {v x y : Plane}
    (hx : dist v x = 1) (hy : dist v y = 1) (hxy : 1 ≤ dist x y) :
    Real.pi / 3 ≤ ccwAngle (dirVec v x) (dirVec v y) ∧
    ccwAngle (dirVec v x) (dirVec v y) ≤ 5 * Real.pi / 3 := by
  have hne_x : v ≠ x := fun h => by subst h; simp at hx
  have hne_y : v ≠ y := fun h => by subst h; simp at hy
  have hux : (dirVec v x) 0 ^ 2 + (dirVec v x) 1 ^ 2 = 1 := dirVec_unit hne_x
  have huy : (dirVec v y) 0 ^ 2 + (dirVec v y) 1 ^ 2 = 1 := dirVec_unit hne_y
  have hsq : dist x y ^ 2 = 2 - 2 * Real.cos (ccwAngle (dirVec v x) (dirVec v y)) := by
    rw [cos_ccwAngle hux huy, dirVec_of_dist_one hx, dirVec_of_dist_one hy]
    have h1 : (x 0 - v 0) ^ 2 + (x 1 - v 1) ^ 2 = 1 := by
      have := plane_dist_sq x v; rw [dist_comm, hx] at this; linarith
    have h2 : (y 0 - v 0) ^ 2 + (y 1 - v 1) ^ 2 = 1 := by
      have := plane_dist_sq y v; rw [dist_comm, hy] at this; linarith
    rw [plane_dist_sq]
    unfold dot2; simp only [PiLp.sub_apply]
    linear_combination h1 + h2
  have hcos_le : Real.cos (ccwAngle (dirVec v x) (dirVec v y)) ≤ 1 / 2 := by
    have : 1 ≤ dist x y ^ 2 := by nlinarith
    linarith
  have hb := ccwAngle_mem_Ico hux huy
  set θ := ccwAngle (dirVec v x) (dirVec v y)
  constructor
  · by_contra hlt; push Not at hlt
    have : Real.cos (Real.pi / 3) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hb.1, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_pi_div_three] at this; linarith
  · by_contra hgt; push Not at hgt
    have : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi - θ) :=
      Real.strictAntiOn_cos ⟨by linarith [hb.2], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_pi_div_three] at this; linarith

/-- Rotation of a vector by `+60°` (CCW). -/
noncomputable def rot60 (u : Plane) : Plane :=
  !₂[(1 / 2) * u 0 - (Real.sqrt 3 / 2) * u 1, (Real.sqrt 3 / 2) * u 0 + (1 / 2) * u 1]

/-- Rotation of a vector by `-60°` (CW). -/
noncomputable def rotNeg60 (u : Plane) : Plane :=
  !₂[(1 / 2) * u 0 + (Real.sqrt 3 / 2) * u 1, -(Real.sqrt 3 / 2) * u 0 + (1 / 2) * u 1]

/-- Interior (`+60°` left-hand) equilateral apex on directed edge `u → v`. -/
noncomputable def qInt (u v : Plane) : Plane := u + rot60 (v - u)

/-- Exterior (`-60°` right-hand) equilateral apex on directed edge `u → v`. -/
noncomputable def qExt (u v : Plane) : Plane := u + rotNeg60 (v - u)

lemma qExt_dists {u v : Plane} (huv : dist u v = 1) :
    dist u (qExt u v) = 1 ∧ dist v (qExt u v) = 1 := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · have hsq : dist u (qExt u v) ^ 2 = 1 := by
      rw [plane_dist_sq]; simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
      change (u 0 - (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)))) ^ 2 +
             (u 1 - (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)))) ^ 2 = 1
      linear_combination hsq_uv + ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 * h3
    nlinarith [dist_nonneg (x := u) (y := qExt u v)]
  · have hsq : dist v (qExt u v) ^ 2 = 1 := by
      rw [plane_dist_sq]; simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
      change (v 0 - (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)))) ^ 2 +
             (v 1 - (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)))) ^ 2 = 1
      linear_combination hsq_uv + ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 * h3
    nlinarith [dist_nonneg (x := v) (y := qExt u v)]

lemma qInt_dists {u v : Plane} (huv : dist u v = 1) :
    dist u (qInt u v) = 1 ∧ dist v (qInt u v) = 1 := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · have hsq : dist u (qInt u v) ^ 2 = 1 := by
      rw [plane_dist_sq]; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (u 0 - (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)))) ^ 2 +
             (u 1 - (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)))) ^ 2 = 1
      linear_combination hsq_uv + ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 * h3
    nlinarith [dist_nonneg (x := u) (y := qInt u v)]
  · have hsq : dist v (qInt u v) ^ 2 = 1 := by
      rw [plane_dist_sq]; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (v 0 - (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)))) ^ 2 +
             (v 1 - (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)))) ^ 2 = 1
      linear_combination hsq_uv + ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 * h3
    nlinarith [dist_nonneg (x := v) (y := qInt u v)]

lemma qExt_ccwAngle_at_v {u v : Plane} (huv : dist u v = 1) :
    ccwAngle (dirVec v u) (dirVec v (qExt u v)) = Real.pi / 3 := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have hq := qExt_dists huv
  have hu1 : (dirVec v u) 0 ^ 2 + (dirVec v u) 1 ^ 2 = 1 := dirVec_unit (fun h => by subst h; simp at huv)
  have hu2 : (dirVec v (qExt u v)) 0 ^ 2 + (dirVec v (qExt u v)) 1 ^ 2 = 1 :=
    dirVec_unit (fun h => by rw [← h] at hq; simp at hq)
  have hcos : Real.cos (ccwAngle (dirVec v u) (dirVec v (qExt u v))) = 1 / 2 := by
    rw [cos_ccwAngle hu1 hu2, dirVec_of_dist_one (by rwa [dist_comm]), dirVec_of_dist_one hq.2]
    unfold dot2; simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
    change (u 0 - v 0) * (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) +
           (u 1 - v 1) * (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) = 1 / 2
    linear_combination (1 / 2) * hsq_uv
  have hsin : Real.sin (ccwAngle (dirVec v u) (dirVec v (qExt u v))) = Real.sqrt 3 / 2 := by
    rw [sin_ccwAngle hu1 hu2, dirVec_of_dist_one (by rwa [dist_comm]), dirVec_of_dist_one hq.2]
    unfold cross2; simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
    change (u 0 - v 0) * (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) -
           (u 1 - v 1) * (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) =
           Real.sqrt 3 / 2
    linear_combination (Real.sqrt 3 / 2) * hsq_uv
  have hb := ccwAngle_mem_Ico hu1 hu2
  have hlt_pi : ccwAngle (dirVec v u) (dirVec v (qExt u v)) < Real.pi := by
    have : 0 < Real.sin (ccwAngle (dirVec v u) (dirVec v (qExt u v))) := by rw [hsin]; positivity
    exact ((ccwAngle_lt_pi_iff hu1 hu2).mpr (by rwa [← sin_ccwAngle hu1 hu2])).2
  have hcos_eq : Real.cos (ccwAngle (dirVec v u) (dirVec v (qExt u v))) = Real.cos (Real.pi / 3) := by
    rw [hcos, Real.cos_pi_div_three]
  exact Real.injOn_cos ⟨hb.1, le_of_lt hlt_pi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq

lemma qExt_cyclic {u v : Plane} : qExt v (qExt u v) = u := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext c; fin_cases c
  · simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
    change v 0 + ((1 / 2) * (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) +
      (Real.sqrt 3 / 2) * (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1)) = u 0
    linear_combination -(1 / 4) * (v 0 - u 0) * h3
  · simp only [qExt, rotNeg60, PiLp.add_apply, PiLp.sub_apply]
    change v 1 + (-(Real.sqrt 3 / 2) * (u 0 + ((1 / 2) * (v 0 - u 0) + (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) +
      (1 / 2) * (u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1)) = u 1
    linear_combination -(1 / 4) * (v 1 - u 1) * h3

/-- Any common unit-distance neighbor of `u` and `v` (`dist u v = 1`) is either `qInt u v` or `qExt u v`! -/
lemma common_unit_nb_eq_qInt_or_qExt {u v w : Plane}
    (huv : dist u v = 1) (huw : dist u w = 1) (hvw : dist v w = 1) :
    w = qInt u v ∨ w = qExt u v := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have hsq_uw : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq w u; rw [dist_comm, huw] at this; linarith
  have hsq_vw : (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 = 1 := by
    have := plane_dist_sq w v; rw [dist_comm, hvw] at this; linarith
  set e0 := v 0 - u 0
  set e1 := v 1 - u 1
  set d0 := w 0 - u 0
  set d1 := w 1 - u 1
  have hdot : e0 * d0 + e1 * d1 = 1 / 2 := by
    have : (d0 - e0) ^ 2 + (d1 - e1) ^ 2 = 1 := by
      have : d0 - e0 = w 0 - v 0 := by simp [d0, e0]
      have : d1 - e1 = w 1 - v 1 := by simp [d1, e1]
      linarith
    linear_combination (1 / 2) * (hsq_uv + hsq_uw - this)
  have hcross_sq : (e0 * d1 - e1 * d0) ^ 2 = 3 / 4 := by
    have hlag : (e0 * d0 + e1 * d1) ^ 2 + (e0 * d1 - e1 * d0) ^ 2 =
        (e0 ^ 2 + e1 ^ 2) * (d0 ^ 2 + d1 ^ 2) := by ring
    rw [hdot, hsq_uv, hsq_uw] at hlag; linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcross : e0 * d1 - e1 * d0 = Real.sqrt 3 / 2 ∨ e0 * d1 - e1 * d0 = -(Real.sqrt 3 / 2) := by
    have : (e0 * d1 - e1 * d0 - Real.sqrt 3 / 2) * (e0 * d1 - e1 * d0 + Real.sqrt 3 / 2) = 0 := by
      linear_combination hcross_sq - (1 / 4) * h3
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hcross with hc | hc
  · left; ext coord; fin_cases coord
    · change w 0 = u 0 + ((1 / 2) * e0 - (Real.sqrt 3 / 2) * e1)
      linear_combination e0 * hdot - e1 * hc + (u 0 - w 0) * hsq_uv
    · change w 1 = u 1 + ((Real.sqrt 3 / 2) * e0 + (1 / 2) * e1)
      linear_combination e1 * hdot + e0 * hc + (u 1 - w 1) * hsq_uv
  · right; ext coord; fin_cases coord
    · change w 0 = u 0 + ((1 / 2) * e0 + (Real.sqrt 3 / 2) * e1)
      linear_combination e0 * hdot - e1 * hc + (u 0 - w 0) * hsq_uv
    · change w 1 = u 1 + (-(Real.sqrt 3 / 2) * e0 + (1 / 2) * e1)
      linear_combination e1 * hdot + e0 * hc + (u 1 - w 1) * hsq_uv

/-- **Penny-Cycle-to-`SimplePoly` Constructor:** Any `Nodup` list `l` of length `≥ 3` of points
in a penny set `X` with unit-distance consecutive cyclic edges is a `SimplePoly`! -/
def pennyCycleToPoly {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (l : List Plane) (hlen : 3 ≤ l.length) (hnd : l.Nodup)
    (hmem : ∀ p ∈ l, p ∈ X)
    (hedges : ∀ i : Fin l.length,
      dist (l.get i) (l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩) = 1) :
    SimplePoly where
  verts := l
  len_ge := hlen
  nodup := hnd
  edges_disjoint := by
    intro i j; dsimp only; intro hij
    have hinj : ∀ a b : Fin l.length, l.get a = l.get b → a = b := fun a b h =>
      (List.nodup_iff_injective_get.mp hnd) h
    have hsep : ∀ a b : Fin l.length, a ≠ b → 1 ≤ dist (l.get a) (l.get b) :=
      fun a b hab => hX (hmem _ (List.get_mem l a)) (hmem _ (List.get_mem l b)) (fun h => hab (hinj a b h))
    constructor
    · rintro ⟨h1, h2⟩
      have hni_ne_nj : (⟨(i.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩ : Fin l.length) ≠
          ⟨(j.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩ := by
        intro h; apply hij; ext
        have hv := congrArg Fin.val h; dsimp only at hv
        by_cases hi : i.val + 1 = l.length <;> by_cases hj : j.val + 1 = l.length
        · omega
        · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_fn : ∀ a b : Fin l.length, a ≠ b → l.get a ≠ l.get b := fun a b hab h => hab (hinj a b h)
      exact penny_edges_disjoint_aux (hedges i) (hedges j)
        (hsep i j hij) (hsep i _ h2.symm) (hsep _ j h1) (hsep _ _ hni_ne_nj)
        (hne_fn i j hij) (hne_fn i _ h2.symm) (hne_fn _ j h1) (hne_fn _ _ hni_ne_nj)
    · intro h
      have hi_ne_nj : i ≠ ⟨(j.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have hv1 := congrArg Fin.val h; dsimp only at hv1
        have hv2 := congrArg Fin.val heq; dsimp only at hv2
        by_cases hi : i.val + 1 = l.length
        · rw [hi, Nat.mod_self] at hv1; rw [← hv1, zero_add, Nat.mod_eq_of_lt (by omega)] at hv2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1
          by_cases hj : j.val + 1 = l.length
          · rw [hj, Nat.mod_self] at hv2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
      have hdi : dist (l.get j) (l.get i) = 1 := by
        rw [← h, dist_comm]; exact hedges i
      rw [h, closedSeg_symm (l.get i) (l.get j)]
      exact penny_edges_share_endpoint hdi (hedges j) (fun heq => hi_ne_nj (hinj _ _ heq))

/-- Any unit-distance segment `(x, y)` in a penny set `X` that is not an edge of a penny polygon
`P` has its open segment `openSeg x y` strictly disjoint from `P.boundary`. -/
private lemma penny_openSeg_disjoint_poly {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun a b => 1 ≤ dist a b))
    (P : SimplePoly)
    (hP_mem : ∀ i : Fin P.verts.length, P.v i ∈ X)
    (hP_edge : ∀ i : Fin P.verts.length, dist (P.v i) (P.v (P.next i)) = 1)
    {x y : Plane} (hxX : x ∈ X) (hyX : y ∈ X) (hxy : dist x y = 1)
    (hnot_edge : ∀ i : Fin P.verts.length, ¬ ({x, y} = ({P.v i, P.v (P.next i)} : Set Plane))) :
    Disjoint (openSeg x y) P.boundary := by
  have hxy_ne : x ≠ y := fun h => by rw [h, dist_self] at hxy; norm_num at hxy
  rw [Set.disjoint_left]
  intro z hz_open hbd
  obtain ⟨i, hz_ei⟩ := Set.mem_iUnion.mp hbd
  have hz_cl : z ∈ closedSeg x y :=
    mem_closedSeg_iff_endpoints_or_openSeg.mpr (Or.inr (Or.inr hz_open))
  have hz_ne_x : z ≠ x := by
    intro hzx; rcases hz_open with ⟨r, hr0, hr1, hr_eq⟩
    rw [hzx] at hr_eq
    apply hxy_ne; ext c; have := congrArg (fun p : Plane => p c) hr_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    have : r * (y c - x c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have hz_ne_y : z ≠ y := by
    intro hzy; rcases hz_open with ⟨r, hr0, hr1, hr_eq⟩
    rw [hzy] at hr_eq
    apply hxy_ne; ext c; have := congrArg (fun p : Plane => p c) hr_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    have : (1 - r) * (y c - x c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have huX : P.v i ∈ X := hP_mem i
  have hvX : P.v (P.next i) ∈ X := hP_mem (P.next i)
  have huv : dist (P.v i) (P.v (P.next i)) = 1 := hP_edge i
  by_cases hxu : x = P.v i
  · have hyv : y ≠ P.v (P.next i) := fun h => hnot_edge i (by rw [hxu, h])
    have hinter := penny_edges_share_endpoint (by rw [hxu] at hxy; exact hxy) huv hyv
    have hmem : z ∈ closedSeg (P.v i) y ∩ closedSeg (P.v i) (P.v (P.next i)) :=
      ⟨by rwa [← hxu], hz_ei⟩
    rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_x (hmem.trans hxu.symm)
  · by_cases hxv : x = P.v (P.next i)
    · have hyu : y ≠ P.v i := fun h => hnot_edge i (by rw [hxv, h, Set.pair_comm])
      have hinter := penny_edges_share_endpoint (by rw [hxv] at hxy; exact hxy)
        (by rwa [dist_comm]) hyu
      have hz_ei' : z ∈ closedSeg (P.v (P.next i)) (P.v i) := by rwa [closedSeg_symm]
      have hmem : z ∈ closedSeg (P.v (P.next i)) y ∩ closedSeg (P.v (P.next i)) (P.v i) :=
        ⟨by rwa [← hxv], hz_ei'⟩
      rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_x (hmem.trans hxv.symm)
    · by_cases hyu : y = P.v i
      · have hinter := penny_edges_share_endpoint (by rw [dist_comm, hyu] at hxy; exact hxy)
          huv hxv
        have hz_cl' : z ∈ closedSeg (P.v i) x := by rw [← hyu, closedSeg_symm]; exact hz_cl
        have hmem : z ∈ closedSeg (P.v i) x ∩ closedSeg (P.v i) (P.v (P.next i)) :=
          ⟨hz_cl', hz_ei⟩
        rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_y (hmem.trans hyu.symm)
      · by_cases hyv : y = P.v (P.next i)
        · have hinter := penny_edges_share_endpoint (by rw [dist_comm, hyv] at hxy; exact hxy)
            (by rwa [dist_comm]) hxu
          have hz_cl' : z ∈ closedSeg (P.v (P.next i)) x := by rw [← hyv, closedSeg_symm]; exact hz_cl
          have hz_ei' : z ∈ closedSeg (P.v (P.next i)) (P.v i) := by rwa [closedSeg_symm]
          have hmem : z ∈ closedSeg (P.v (P.next i)) x ∩ closedSeg (P.v (P.next i)) (P.v i) :=
            ⟨hz_cl', hz_ei'⟩
          rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_y (hmem.trans hyv.symm)
        · exact Set.disjoint_left.mp (penny_edges_disjoint_aux hxy huv
            (hX hxX huX hxu) (hX hxX hvX hxv) (hX hyX huX hyu) (hX hyX hvX hyv)
            hxu hxv hyu hyv) hz_cl hz_ei

/-! ## Section 5.2: `argmin` RotationSystemss Dart Permutation & Simple-Cycle Theorem -/

/-- A unit-distance walk in `X` avoiding vertex `v` from `a` to `b`. -/
def UnitWalkAvoid (X : Finset Plane) (v a b : Plane) : Prop :=
  ∃ p : List Plane,
    p.head? = some a ∧
    p.getLast? = some b ∧
    (∀ u ∈ p, u ∈ X ∧ u ≠ v) ∧
    p.IsChain (fun x y => dist x y = 1)

/-- Finite set of directed unit-distance darts `(u, v)` in `X`. -/
noncomputable def dartSet (X : Finset Plane) : Finset (Plane × Plane) :=
  (X ×ˢ X).filter (fun d => dist d.1 d.2 = 1)

/-- CCW-first neighbor `w ∈ (unitNbs X v).erase u` minimizing `ccwAngle (dirVec v u) (dirVec v w)`. -/
noncomputable def nextOuterVert (X : Finset Plane) (u v : Plane) : Plane :=
  if h : ((unitNbs X v).erase u).Nonempty then
    Classical.choose (Finset.exists_min_image ((unitNbs X v).erase u)
      (fun w => ccwAngle (dirVec v u) (dirVec v w)) h)
  else u

lemma nextOuterVert_spec {X : Finset Plane} {u v : Plane}
    (hne : ((unitNbs X v).erase u).Nonempty) :
    let w := nextOuterVert X u v
    w ∈ unitNbs X v ∧ w ≠ u ∧
    ∀ z ∈ unitNbs X v, z ≠ u →
      ccwAngle (dirVec v u) (dirVec v w) ≤ ccwAngle (dirVec v u) (dirVec v z) := by
  dsimp only [nextOuterVert]
  rw [dite_eq_left hne]
  have hspec := Classical.choose_spec (Finset.exists_min_image ((unitNbs X v).erase u)
    (fun w => ccwAngle (dirVec v u) (dirVec v w)) hne)
  have hmem := Finset.mem_erase.mp hspec.1
  exact ⟨hmem.2, hmem.1, fun z hz hzu => hspec.2 z (Finset.mem_erase.mpr ⟨hzu, hz⟩)⟩

lemma nextOuterVert_strict {X : Finset Plane} {u v : Plane}
    (hu : dist v u = 1) (hne : ((unitNbs X v).erase u).Nonempty)
    {z : Plane} (hz : z ∈ unitNbs X v) (hzu : z ≠ u) (hzw : z ≠ nextOuterVert X u v) :
    ccwAngle (dirVec v u) (dirVec v (nextOuterVert X u v)) < ccwAngle (dirVec v u) (dirVec v z) := by
  have hsp := nextOuterVert_spec hne
  refine lt_of_le_of_ne (hsp.2.2 z hz hzu) ?_
  intro heq
  apply hzw
  have hw_d : dist v (nextOuterVert X u v) = 1 := (Finset.mem_filter.mp hsp.1).2
  have hz_d : dist v z = 1 := (Finset.mem_filter.mp hz).2
  have hdir_eq : dirVec v (nextOuterVert X u v) = dirVec v z :=
    unit_eq_of_ccwAngle_eq (dirVec_unit (fun h => by subst h; simp at hu))
      (dirVec_unit (fun h => by rw [← h] at hw_d; simp at hw_d))
      (dirVec_unit (fun h => by rw [← h] at hz_d; simp at hz_d)) heq
  rw [dirVec_of_dist_one hw_d, dirVec_of_dist_one hz_d] at hdir_eq
  ext c; have := congrArg (fun p : Plane => p c) hdir_eq; simp at this; linarith

/-- Rotation-system dart permutation `σ(u, v) = (v, nextOuterVert X u v)`. -/
noncomputable def outerSigma (X : Finset Plane) (d : Plane × Plane) : Plane × Plane :=
  (d.2, nextOuterVert X d.1 d.2)

lemma outerSigma_mem {X : Finset Plane} (hdeg : ∀ x ∈ X, 2 ≤ (unitNbs X x).card)
    {d : Plane × Plane} (hd : d ∈ dartSet X) : outerSigma X d ∈ dartSet X := by
  simp only [dartSet, Finset.mem_filter, Finset.mem_product] at hd ⊢
  have hne : ((unitNbs X d.2).erase d.1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem]
    · have := hdeg d.2 hd.1.2; omega
    · exact Finset.mem_filter.mpr ⟨hd.1.1, by rw [dist_comm]; exact hd.2⟩
  have hsp := nextOuterVert_spec hne
  have hw := Finset.mem_filter.mp hsp.1
  exact ⟨⟨hd.1.2, hw.1⟩, hw.2⟩

lemma outerSigma_injOn {X : Finset Plane} (hdeg : ∀ x ∈ X, 2 ≤ (unitNbs X x).card) :
    Set.InjOn (outerSigma X) (dartSet X : Set (Plane × Plane)) := by
  intro d1 hd1 d2 hd2 heq
  have hd1' : d1 ∈ dartSet X := hd1
  have hd2' : d2 ∈ dartSet X := hd2
  simp only [dartSet, Finset.mem_filter, Finset.mem_product] at hd1' hd2'
  have hv_eq : d1.2 = d2.2 := congrArg Prod.fst heq
  have hw_eq : nextOuterVert X d1.1 d1.2 = nextOuterVert X d2.1 d2.2 := congrArg Prod.snd heq
  rcases d1 with ⟨u1, v1⟩; rcases d2 with ⟨u2, v2⟩
  dsimp only at hv_eq hw_eq hd1' hd2'
  subst hv_eq
  suffices h : u1 = u2 by rw [h]
  by_contra hne
  have hne1 : ((unitNbs X v1).erase u1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem]
    · have := hdeg v1 hd1'.1.2; omega
    · exact Finset.mem_filter.mpr ⟨hd1'.1.1, by rw [dist_comm]; exact hd1'.2⟩
  have hne2 : ((unitNbs X v1).erase u2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem]
    · have := hdeg v1 hd2'.1.2; omega
    · exact Finset.mem_filter.mpr ⟨hd2'.1.1, by rw [dist_comm]; exact hd2'.2⟩
  set w := nextOuterVert X u1 v1
  have hw_eq2 : nextOuterVert X u2 v1 = w := hw_eq.symm
  have hsp1 := nextOuterVert_spec hne1
  have hsp2 := nextOuterVert_spec hne2
  have hu1_nb : u1 ∈ unitNbs X v1 := Finset.mem_filter.mpr ⟨hd1'.1.1, by rw [dist_comm]; exact hd1'.2⟩
  have hu2_nb : u2 ∈ unitNbs X v1 := Finset.mem_filter.mpr ⟨hd2'.1.1, by rw [dist_comm]; exact hd2'.2⟩
  have hw_ne_u1 : w ≠ u1 := hsp1.2.1
  have hw_ne_u2 : w ≠ u2 := by rw [← hw_eq2]; exact hsp2.2.1
  have hlt1 : ccwAngle (dirVec v1 u1) (dirVec v1 w) < ccwAngle (dirVec v1 u1) (dirVec v1 u2) :=
    nextOuterVert_strict (by rw [dist_comm]; exact hd1'.2) hne1 hu2_nb (Ne.symm hne) hw_ne_u2.symm
  have hlt2 : ccwAngle (dirVec v1 u2) (dirVec v1 w) < ccwAngle (dirVec v1 u2) (dirVec v1 u1) := by
    rw [← hw_eq2]
    exact nextOuterVert_strict (by rw [dist_comm]; exact hd2'.2) hne2 hu1_nb hne (by rw [hw_eq2]; exact hw_ne_u1.symm)
  have hu1_u : (dirVec v1 u1) 0 ^ 2 + (dirVec v1 u1) 1 ^ 2 = 1 :=
    dirVec_unit (fun h => by subst h; simp at hd1')
  have hu2_u : (dirVec v1 u2) 0 ^ 2 + (dirVec v1 u2) 1 ^ 2 = 1 :=
    dirVec_unit (fun h => by subst h; simp at hd2')
  have hw_u : (dirVec v1 w) 0 ^ 2 + (dirVec v1 w) 1 ^ 2 = 1 := by
    have hdw := (Finset.mem_filter.mp hsp1.1).2
    exact dirVec_unit (dist_ne_zero.mp (by rw [hdw]; norm_num))
  have hdir12_ne : dirVec v1 u1 ≠ dirVec v1 u2 := by
    intro h; apply hne
    rw [dirVec_of_dist_one (by rw [dist_comm]; exact hd1'.2),
        dirVec_of_dist_one (by rw [dist_comm]; exact hd2'.2)] at h
    ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
  have hdirw2_ne : dirVec v1 w ≠ dirVec v1 u2 := by
    intro h; apply hw_ne_u2
    rw [dirVec_of_dist_one (Finset.mem_filter.mp hsp1.1).2,
        dirVec_of_dist_one (by rw [dist_comm]; exact hd2'.2)] at h
    ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
  have hadd := ccwAngle_add hu1_u hw_u hu2_u (le_of_lt hlt1)
  have hsym12 := ccwAngle_add_symm hu1_u hu2_u hdir12_ne
  have hsymw2 := ccwAngle_add_symm hw_u hu2_u hdirw2_ne
  linarith [ccwAngle_mem_Ico hu1_u hw_u]

/-- Algebraic equivalence: `z` strictly in the right sector of `(uout, uin)` iff
`ccwAngle uin z < ccwAngle uin uout`. -/
lemma right_sector_iff_ccw_from_in {uout uin uz : Plane}
    (hout : uout 0 ^ 2 + uout 1 ^ 2 = 1) (hin : uin 0 ^ 2 + uin 1 ^ 2 = 1)
    (hz : uz 0 ^ 2 + uz 1 ^ 2 = 1)
    (hne_oi : uout ≠ uin) (hne_zo : uz ≠ uout) (hne_zi : uz ≠ uin) :
    ccwAngle uout uin < ccwAngle uout uz ↔ ccwAngle uin uz < ccwAngle uin uout := by
  have hsym := ccwAngle_add_symm hout hin hne_oi
  have hpos_zi := ccwAngle_pos_of_ne hin hz hne_zi.symm
  have hpos_zo := ccwAngle_pos_of_ne hout hz hne_zo.symm
  have hbo := ccwAngle_mem_Ico hout hz
  have hbi := ccwAngle_mem_Ico hin hz
  constructor
  · intro hgt
    have hadd := ccwAngle_add hout hin hz (le_of_lt hgt)
    linarith [hbo.2]
  · intro hlt
    by_contra hle; push Not at hle
    have hlt' : ccwAngle uout uz < ccwAngle uout uin := by
      refine lt_of_le_of_ne hle ?_
      intro heq; exact hne_zi (unit_eq_of_ccwAngle_eq hout hz hin heq)
    have hadd := ccwAngle_add hout hz hin (le_of_lt hlt')
    have hsym_zi := ccwAngle_add_symm hz hin hne_zi
    linarith [hpos_zo]

/-- **Outer Boundary Package `(O0)–(O3)`:** A simple polygon `poly` tracing the CCW outer
boundary of a 2-connected penny graph `X` (`δ ≥ 3`), with interior on the left (`leftSideVal = true`),
exact angle sum `(t - 2)π`, all incident edges inside the interior sector `(O2)`, and no exterior
equilateral apex in `X` `(O3)`. -/
structure OuterBoundary (X : Finset Plane) where
  poly : SimplePoly
  mem_X : ∀ i : Fin poly.verts.length, poly.v i ∈ X
  edge_dist_one : ∀ i : Fin poly.verts.length, dist (poly.v i) (poly.v (poly.next i)) = 1
  left_true : leftSideVal poly = true
  angle_sum : angleSum poly = ((poly.verts.length : ℝ) - 2) * Real.pi
  nb_in_sector : ∀ (i : Fin poly.verts.length) (z : Plane),
    z ∈ unitNbs X (poly.v i) →
      ccwAngle (dirVec (poly.v i) (poly.v (poly.next i))) (dirVec (poly.v i) z) ≤ poly.polyAngle i
  qExt_not_mem : ∀ i : Fin poly.verts.length,
    qExt (poly.v i) (poly.v (poly.next i)) ∉ X

/-- Lexicographically minimum point of a nonempty `Finset Plane`. -/
lemma exists_finset_lexMin (X : Finset Plane) (hXne : X.Nonempty) :
    ∃ v0 ∈ X, ∀ y ∈ X, y ≠ v0 → lexLt v0 y := by
  let xs : Finset ℝ := X.image (fun p => p 0)
  set xmin := xs.min' (hXne.image _)
  let Sx : Finset Plane := X.filter (fun p => p 0 = xmin)
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨p, hpX, hp⟩ := Finset.mem_image.mp (Finset.min'_mem xs (hXne.image _))
    exact ⟨p, Finset.mem_filter.mpr ⟨hpX, hp⟩⟩
  let ys : Finset ℝ := Sx.image (fun p => p 1)
  obtain ⟨v0, hv0_Sx, hv0_y⟩ := Finset.mem_image.mp (Finset.min'_mem ys (hSx_ne.image _))
  have hv0_X : v0 ∈ X := (Finset.mem_filter.mp hv0_Sx).1
  have hv0_x : v0 0 = xmin := (Finset.mem_filter.mp hv0_Sx).2
  refine ⟨v0, hv0_X, fun y hyX hyne => ?_⟩
  have hle_x : xmin ≤ y 0 := Finset.min'_le xs _ (Finset.mem_image_of_mem _ hyX)
  rcases lt_or_eq_of_le hle_x with hlt | heq
  · left; linarith
  · right
    have hy_Sx : y ∈ Sx := Finset.mem_filter.mpr ⟨hyX, heq.symm⟩
    have hle_y : v0 1 ≤ y 1 := by
      rw [hv0_y]; exact Finset.min'_le ys _ (Finset.mem_image_of_mem _ hy_Sx)
    rcases lt_or_eq_of_le hle_y with hlt_y | heq_y
    · exact ⟨by linarith, hlt_y⟩
    · exfalso; apply hyne; ext c; fin_cases c
      · change y 0 = v0 0; linarith
      · change y 1 = v0 1; linarith

/-- **Main Outer-Face Walk Theorem:** Every 2-connected penny graph `X` with minimum degree `≥ 3`
admits a simple CCW outer-face boundary cycle `OuterBoundary X` satisfying `(O0)–(O3)`! -/
theorem exists_outer_boundary (X : Finset Plane) (hXne : X.Nonempty)
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (hdeg : ∀ x ∈ X, 3 ≤ (unitNbs X x).card)
    (h2conn : ∀ v ∈ X, ∀ a ∈ X, ∀ b ∈ X, a ≠ v → b ≠ v → UnitWalkAvoid X v a b) :
    Nonempty (OuterBoundary X) := by
  have hdeg2 : ∀ x ∈ X, 2 ≤ (unitNbs X x).card := fun x hx => le_trans (by omega) (hdeg x hx)
  -- Step 1: Pick lex-min v0 ∈ X, lowest-slope neighbor v1, highest-slope neighbor vlast via wW = (-1, 0)
  obtain ⟨v0, hv0X, hv0_lex⟩ := exists_finset_lexMin X hXne
  have hnb0_ne : (unitNbs X v0).Nonempty := Finset.card_pos.mp (by have := hdeg v0 hv0X; omega)
  set wW : Plane := !₂[-1, 0]
  have hwW_u : wW 0 ^ 2 + wW 1 ^ 2 = 1 := by simp [wW]
  have hwW_ang : unitAngle wW = Real.pi := by unfold unitAngle; simp [wW]
  have hccw_wW_range : ∀ y ∈ unitNbs X v0,
      Real.pi / 2 < ccwAngle wW (dirVec v0 y) ∧ ccwAngle wW (dirVec v0 y) ≤ 3 * Real.pi / 2 := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hdy : dist v0 y = 1 := (Finset.mem_filter.mp hy).2
    have hne : y ≠ v0 := fun h => by subst h; simp at hdy
    set w := dirVec v0 y
    have hwu : w 0 ^ 2 + w 1 ^ 2 = 1 := dirVec_unit hne.symm
    have hwb := unitAngle_mem_Ico hwu
    have hcos := cos_unitAngle hwu
    have hsin := sin_unitAngle hwu
    have hrh : 0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1) := by
      rcases hv0_lex y hyX hne with hx | ⟨hx, hy'⟩
      · left; simp only [w, dirVec_of_dist_one hdy, PiLp.sub_apply]; linarith
      · right; simp only [w, dirVec_of_dist_one hdy, PiLp.sub_apply]; exact ⟨by linarith, by linarith⟩
    have hang : unitAngle w ≤ Real.pi / 2 ∨ 3 * Real.pi / 2 < unitAngle w := by
      rcases hrh with hx | ⟨hx0, hy'⟩
      · by_contra h; push Not at h
        rcases le_or_gt (unitAngle w) Real.pi with hle | hgt
        · have := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt h.1) (by linarith [Real.pi_pos]); linarith
        · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi - unitAngle w)
            (by linarith) (by linarith [Real.pi_pos])
          rw [Real.cos_two_pi_sub] at this; linarith
      · left
        have h1 : unitAngle w = Real.pi / 2 := by
          unfold unitAngle; rw [ite_eq_left (le_of_lt hy'), hx0, Real.arccos_zero]
        linarith
    unfold ccwAngle; rw [hwW_ang]
    rcases hang with h1 | h2 <;> split_ifs <;> constructor <;> linarith [Real.pi_pos]
  obtain ⟨v1, hv1_nb, hv1_min⟩ := Finset.exists_min_image (unitNbs X v0)
    (fun y => ccwAngle wW (dirVec v0 y)) hnb0_ne
  obtain ⟨vlast, hvlast_nb, hvlast_max⟩ := Finset.exists_max_image (unitNbs X v0)
    (fun y => ccwAngle wW (dirVec v0 y)) hnb0_ne
  have hv1_ne_vlast : v1 ≠ vlast := by
    intro heq
    have hcard := hdeg v0 hv0X
    obtain ⟨z, hz_nb, hz_ne⟩ : ∃ z ∈ unitNbs X v0, z ≠ v1 := by
      have : ((unitNbs X v0).erase v1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv1_nb]; omega
      obtain ⟨z, hz⟩ := this; exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
    have h1 := hv1_min z hz_nb
    have h2 := hvlast_max z hz_nb; rw [← heq] at h2
    have heq_ang : ccwAngle wW (dirVec v0 z) = ccwAngle wW (dirVec v0 v1) := le_antisymm h2 h1
    have hdz : dist v0 z = 1 := (Finset.mem_filter.mp hz_nb).2
    have hd1 : dist v0 v1 = 1 := (Finset.mem_filter.mp hv1_nb).2
    have hdir : dirVec v0 z = dirVec v0 v1 :=
      unit_eq_of_ccwAngle_eq hwW_u (dirVec_unit (fun h => by rw [← h] at hdz; simp at hdz))
        (dirVec_unit (fun h => by rw [← h] at hd1; simp at hd1)) heq_ang
    rw [dirVec_of_dist_one hdz, dirVec_of_dist_one hd1] at hdir
    apply hz_ne; ext c; have := congrArg (fun p : Plane => p c) hdir; simp at this; linarith
  -- Verify `nextOuterVert X vlast v0 = v1`!
  have hsigma_close : outerSigma X (vlast, v0) = (v0, v1) := by
    unfold outerSigma; congr 1
    have hne_l : ((unitNbs X v0).erase vlast).Nonempty :=
      ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne_vlast, hv1_nb⟩⟩
    set w := nextOuterVert X vlast v0
    have hsp := nextOuterVert_spec hne_l
    have hdl : dist v0 vlast = 1 := (Finset.mem_filter.mp hvlast_nb).2
    have hd1 : dist v0 v1 = 1 := (Finset.mem_filter.mp hv1_nb).2
    have hdw : dist v0 w = 1 := (Finset.mem_filter.mp hsp.1).2
    have hul : (dirVec v0 vlast) 0 ^ 2 + (dirVec v0 vlast) 1 ^ 2 = 1 :=
      dirVec_unit (fun h => by rw [← h] at hdl; simp at hdl)
    have hu1 : (dirVec v0 v1) 0 ^ 2 + (dirVec v0 v1) 1 ^ 2 = 1 :=
      dirVec_unit (fun h => by rw [← h] at hd1; simp at hd1)
    have huw : (dirVec v0 w) 0 ^ 2 + (dirVec v0 w) 1 ^ 2 = 1 :=
      dirVec_unit (fun h => by rw [← h] at hdw; simp at hdw)
    by_contra hne_w1
    have hlt_w : ccwAngle (dirVec v0 vlast) (dirVec v0 w) < ccwAngle (dirVec v0 vlast) (dirVec v0 v1) :=
      nextOuterVert_strict hdl hne_l hv1_nb hv1_ne_vlast (Ne.symm hne_w1)
    -- Every neighbor y ∈ unitNbs X v0 \ {vlast} has ccwAngle wW y < ccwAngle wW vlast,
    -- so ccwAngle vlast y = 2π - (ccwAngle wW vlast - ccwAngle wW y) is minimized iff ccwAngle wW y is minimized!
    have hformula : ∀ y ∈ unitNbs X v0, y ≠ vlast →
        ccwAngle (dirVec v0 vlast) (dirVec v0 y) =
          2 * Real.pi - (ccwAngle wW (dirVec v0 vlast) - ccwAngle wW (dirVec v0 y)) := by
      intro y hy hyl
      have hdy : dist v0 y = 1 := (Finset.mem_filter.mp hy).2
      have huy : (dirVec v0 y) 0 ^ 2 + (dirVec v0 y) 1 ^ 2 = 1 :=
        dirVec_unit (fun h => by rw [← h] at hdy; simp at hdy)
      have hle : ccwAngle wW (dirVec v0 y) ≤ ccwAngle wW (dirVec v0 vlast) := hvlast_max y hy
      have hadd := ccwAngle_add hwW_u huy hul hle
      have hdir_ne : dirVec v0 y ≠ dirVec v0 vlast := by
        intro h; apply hyl; rw [dirVec_of_dist_one hdy, dirVec_of_dist_one hdl] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hsym := ccwAngle_add_symm huy hul hdir_ne
      linarith
    have hf1 := hformula v1 hv1_nb hv1_ne_vlast
    have hfw := hformula w hsp.1 hsp.2.1
    have hmin_w := hv1_min w hsp.1
    linarith
  -- Step 2: Finite periodic orbit of `outerSigma X` starting from `d0 = (v0, v1)`
  set d0 : Plane × Plane := (v0, v1)
  have hd0_mem : d0 ∈ dartSet X := by
    simp only [dartSet, d0, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hv0X, (Finset.mem_filter.mp hv1_nb).1⟩, (Finset.mem_filter.mp hv1_nb).2⟩
  have hiter_mem : ∀ n : ℕ, (outerSigma X)^[n] d0 ∈ dartSet X := by
    intro n; induction n with
    | zero => exact hd0_mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ih
  have hex_per : ∃ n : ℕ, 0 < n ∧ (outerSigma X)^[n] d0 = d0 := by
    let M := (dartSet X).card
    have hmaps : Set.MapsTo (fun i : ℕ => (outerSigma X)^[i] d0) (Finset.range (M + 1) : Set ℕ)
        (dartSet X : Set (Plane × Plane)) := fun i _ => hiter_mem i
    have hnot_inj : ¬ Set.InjOn (fun i : ℕ => (outerSigma X)^[i] d0) (Finset.range (M + 1) : Set ℕ) := by
      intro hinj
      have hle := Finset.card_le_card_of_injOn (fun i => (outerSigma X)^[i] d0) hmaps hinj
      simp only [Finset.card_range] at hle; omega
    simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnot_inj
    obtain ⟨a, ha, b, hb, hab_eq, hab_ne⟩ := hnot_inj
    have hcancel : ∀ (k : ℕ) {x y : Plane × Plane}, x ∈ dartSet X → y ∈ dartSet X →
        (outerSigma X)^[k] x = (outerSigma X)^[k] y → x = y := by
      intro k; induction k with
      | zero => intro x y _ _ h; exact h
      | succ k ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        have hmx : ∀ m, (outerSigma X)^[m] x ∈ dartSet X := by
          intro m; induction m with | zero => exact hx | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
        have hmy : ∀ m, (outerSigma X)^[m] y ∈ dartSet X := by
          intro m; induction m with | zero => exact hy | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
        exact ih hx hy (outerSigma_injOn hdeg2 (hmx k) (hmy k) h)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨b - a, by omega, hcancel a (hiter_mem (b - a)) hd0_mem ?_⟩
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab_eq.symm
    · refine ⟨a - b, by omega, hcancel b (hiter_mem (a - b)) hd0_mem ?_⟩
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab_eq
  classical
  set t := Nat.find hex_per
  have ht_pos : 0 < t := (Nat.find_spec hex_per).1
  have ht_per : (outerSigma X)^[t] d0 = d0 := (Nat.find_spec hex_per).2
  have ht_min : ∀ n, 0 < n → n < t → (outerSigma X)^[n] d0 ≠ d0 := fun n h0 hlt =>
    fun h => Nat.find_min hex_per hlt ⟨h0, h⟩
  have hdart_inj : ∀ i j, i < t → j < t → (outerSigma X)^[i] d0 = (outerSigma X)^[j] d0 → i = j := by
    intro i j hi hj heq
    by_contra hne
    have hcancel : ∀ (k : ℕ) {x y : Plane × Plane}, x ∈ dartSet X → y ∈ dartSet X →
        (outerSigma X)^[k] x = (outerSigma X)^[k] y → x = y := by
      intro k; induction k with
      | zero => intro x y _ _ h; exact h
      | succ k ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        have hmx : ∀ m, (outerSigma X)^[m] x ∈ dartSet X := by
          intro m; induction m with | zero => exact hx | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
        have hmy : ∀ m, (outerSigma X)^[m] y ∈ dartSet X := by
          intro m; induction m with | zero => exact hy | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
        exact ih hx hy (outerSigma_injOn hdeg2 (hmx k) (hmy k) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht_min (j - i) (by omega) (by omega)
        (hcancel i (hiter_mem (j - i)) hd0_mem (by rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm))
    · exact ht_min (i - j) (by omega) (by omega)
        (hcancel j (hiter_mem (i - j)) hd0_mem (by rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq))
  let wf : ℕ → Plane := fun i => ((outerSigma X)^[i] d0).1
  have hdart_eq : ∀ i : ℕ, (outerSigma X)^[i] d0 = (wf i, wf (i + 1)) := by
    intro i; apply Prod.ext
    · rfl
    · dsimp only [wf]; rw [Function.iterate_succ_apply']; rfl
  have hwf_mod : ∀ i : ℕ, wf (i + t) = wf i := by
    intro i; dsimp only [wf]; rw [Function.iterate_add_apply, ht_per]
  have hwf_mem : ∀ i : ℕ, wf i ∈ X := fun i => (Finset.mem_product.mp (Finset.mem_filter.mp (hiter_mem i)).1).1
  have hwf_dist : ∀ i : ℕ, dist (wf i) (wf (i + 1)) = 1 := fun i => by
    have := (Finset.mem_filter.mp (hiter_mem i)).2
    rwa [hdart_eq i] at this
  have hwf_step : ∀ i : ℕ, wf (i + 2) = nextOuterVert X (wf i) (wf (i + 1)) := by
    intro i
    have h1 := hdart_eq (i + 1)
    rw [Function.iterate_succ_apply', hdart_eq i] at h1
    exact (congrArg Prod.snd h1).symm
  have hwf_0 : wf 0 = v0 := rfl
  have hwf_1 : wf 1 = v1 := by
    have := hdart_eq 0; simp only [Function.iterate_zero_apply, d0] at this
    exact (congrArg Prod.snd this).symm
  have hwf_last : wf (t - 1) = vlast := by
    have hd_last : (outerSigma X)^[t - 1] d0 = (vlast, v0) := by
      have hlast_mem : (vlast, v0) ∈ dartSet X := by
        simp only [dartSet, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(Finset.mem_filter.mp hvlast_nb).1, hv0X⟩, by rw [dist_comm]; exact (Finset.mem_filter.mp hvlast_nb).2⟩
      apply outerSigma_injOn hdeg2 (hiter_mem (t - 1)) hlast_mem
      have hsucc : outerSigma X ((outerSigma X)^[t - 1] d0) = (outerSigma X)^[t] d0 := by
        rw [← Function.iterate_succ_apply' (outerSigma X) (t - 1) d0, show (t - 1).succ = t by omega]
      rw [hsucc, ht_per, hsigma_close]
    exact congrArg Prod.fst hd_last
  have ht_ge3 : 3 ≤ t := by
    by_contra hlt; push Not at hlt
    have ht12 : t = 1 ∨ t = 2 := by omega
    rcases ht12 with ht1 | ht2
    · have h0 : wf 1 = wf 0 := by simpa [ht1] using hwf_mod 0
      have := hwf_dist 0; rw [h0, dist_self] at this; norm_num at this
    · have h0 : wf 2 = wf 0 := by simpa [ht2] using hwf_mod 0
      rw [hwf_step 0] at h0
      have hne : ((unitNbs X (wf 1)).erase (wf 0)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem]
        · have := hdeg (wf 1) (hwf_mem 1); omega
        · exact Finset.mem_filter.mpr ⟨hwf_mem 0, by rw [dist_comm]; exact hwf_dist 0⟩
      exact (nextOuterVert_spec hne).2.1 h0
  -- Step 3: Prove `verts = (List.range t).map wf` is `Nodup` using `inPoly` + 2-connectivity!
  let cVerts : List Plane := (List.range t).map wf
  have hcVerts_nodup : cVerts.Nodup := by
    by_contra hnot_nd
    -- Some pair `0 ≤ a < b < t` has `wf a = wf b`!
    have hex_dup : ∃ d : ℕ, 0 < d ∧ d < t ∧ ∃ a : ℕ, a + d < t ∧ wf a = wf (a + d) := by
      rw [List.nodup_iff_injective_get] at hnot_nd
      simp only [Function.Injective, not_forall] at hnot_nd
      obtain ⟨i, j, heq, hne⟩ := hnot_nd
      have hi : i.val < t := by simpa [cVerts] using i.isLt
      have hj : j.val < t := by simpa [cVerts] using j.isLt
      simp only [cVerts, List.get_eq_getElem, List.getElem_map, List.getElem_range] at heq
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨j.val - i.val, by omega, by omega, i.val, by omega, by rwa [show i.val + (j.val - i.val) = j.val by omega]⟩
      · exact ⟨i.val - j.val, by omega, by omega, j.val, by omega,
          by rw [show j.val + (i.val - j.val) = i.val by omega]; exact heq.symm⟩
    set m := Nat.find hex_dup
    have hm_spec : 0 < m ∧ m < t ∧ ∃ a : ℕ, a + m < t ∧ wf a = wf (a + m) := Nat.find_spec hex_dup
    obtain ⟨hm_pos, hm_lt, a, hab_lt, hwa_eq⟩ := hm_spec
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt; push Not at hlt
      rcases (show m = 1 ∨ m = 2 by omega) with hm1 | hm2
      · have h1 : wf a = wf (a + 1) := by rwa [hm1] at hwa_eq
        have := hwf_dist a; rw [← h1, dist_self] at this; norm_num at this
      · have h2 : wf a = wf (a + 2) := by rwa [hm2] at hwa_eq
        rw [hwf_step a] at h2
        have hne : ((unitNbs X (wf (a + 1))).erase (wf a)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem]
          · have := hdeg (wf (a + 1)) (hwf_mem (a + 1)); omega
          · exact Finset.mem_filter.mpr ⟨hwf_mem a, by rw [dist_comm]; exact hwf_dist a⟩
        exact (nextOuterVert_spec hne).2.1 h2.symm
    -- Sub-cycle Q = [wf a, wf (a+1), ..., wf (a+m-1)] is Nodup by minimality of m!
    let qVerts : List Plane := (List.range m).map (fun r => wf (a + r))
    have hq_len : qVerts.length = m := by simp [qVerts]
    have hq_nd : qVerts.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j heq
      have hi : i.val < m := by simpa [qVerts] using i.isLt
      have hj : j.val < m := by simpa [qVerts] using j.isLt
      simp only [qVerts, List.get_eq_getElem, List.getElem_map, List.getElem_range] at heq
      by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Nat.find_min hex_dup (show j.val - i.val < m by omega)
          ⟨by omega, by omega, a + i.val, by omega, by rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]⟩
      · exact Nat.find_min hex_dup (show i.val - j.val < m by omega)
          ⟨by omega, by omega, a + j.val, by omega,
           by rw [show a + j.val + (i.val - j.val) = a + i.val by omega]; exact heq.symm⟩
    have hq_edges : ∀ i : Fin qVerts.length,
        dist (qVerts.get i) (qVerts.get ⟨(i.val + 1) % qVerts.length, Nat.mod_lt _ (by omega)⟩) = 1 := by
      intro i
      have hi : i.val < m := by simpa [qVerts] using i.isLt
      simp only [qVerts, List.get_eq_getElem, List.getElem_map, List.getElem_range, hq_len]
      by_cases hl : i.val + 1 = m
      · rw [hl, Nat.mod_self, add_zero, hwa_eq]
        rw [show a + m = a + i.val + 1 by omega]; exact hwf_dist (a + i.val)
      · rw [Nat.mod_eq_of_lt (by omega), show a + (i.val + 1) = a + i.val + 1 by omega]
        exact hwf_dist (a + i.val)
    let Q : SimplePoly := pennyCycleToPoly hX qVerts (by omega) hq_nd
      (fun p hp => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; exact hwf_mem (a + r)) hq_edges
    have hQ_len : Q.verts.length = m := hq_len
    have hQ_v : ∀ i : Fin Q.verts.length, Q.v i = wf (a + i.val) := fun i => by
      have h1 : Q.v i = qVerts[i.val]'(by omega) := rfl
      rw [h1]; simp only [qVerts, List.getElem_map, List.getElem_range]
    have hQ_edge : ∀ i : Fin Q.verts.length, dist (Q.v i) (Q.v (Q.next i)) = 1 := hq_edges
    set b := a + m
    -- Helper: at every internal vertex `1 ≤ j.val < m` of Q, NO neighbor `z ∈ unitNbs X (Q.v j)` lies in RIGHT sector of Q!
    have hno_right_internal : ∀ (j : Fin Q.verts.length), 1 ≤ j.val →
        ∀ z ∈ unitNbs X (Q.v j), z ≠ Q.v (Q.next j) → z ≠ Q.v (Q.prev j) →
        ¬ (Q.polyAngle j < ccwAngle (dirVec (Q.v j) (Q.v (Q.next j))) (dirVec (Q.v j) z)) := by
      intro j hj1 z hz hzn hzp hright
      have hj_lt : j.val < m := by omega
      have hv_prev : Q.v (Q.prev j) = wf (a + j.val - 1) := by
        have hp : Q.prev j = ⟨j.val - 1, by omega⟩ := by
          ext; simp only [SimplePoly.prev, hQ_len]
          rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hp, hQ_v]; dsimp only; congr 1; omega
      have hv_next : Q.v (Q.next j) = wf (a + j.val + 1) := by
        by_cases hl : j.val + 1 = m
        · have hn : Q.next j = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hQ_len, hl]
          rw [hn, hQ_v]; dsimp only; rw [add_zero, hwa_eq]; congr 1; omega
        · have hn : Q.next j = ⟨j.val + 1, by omega⟩ := by
            ext; simp [SimplePoly.next, hQ_len, Nat.mod_eq_of_lt (show j.val + 1 < m by omega)]
          rw [hn, hQ_v]; dsimp only; rw [add_assoc]
      have hstep_j : Q.v (Q.next j) = nextOuterVert X (Q.v (Q.prev j)) (Q.v j) := by
        rw [hv_next, hv_prev, hQ_v]
        have := hwf_step (a + j.val - 1)
        rw [show a + j.val - 1 + 2 = a + j.val + 1 by omega, show a + j.val - 1 + 1 = a + j.val by omega] at this
        exact this
      have hdz : dist (Q.v j) z = 1 := (Finset.mem_filter.mp hz).2
      have hdn : dist (Q.v j) (Q.v (Q.next j)) = 1 := by
        rw [hQ_v, hv_next]; exact hwf_dist (a + j.val)
      have hdp : dist (Q.v j) (Q.v (Q.prev j)) = 1 := by
        rw [hQ_v, hv_prev, dist_comm, show a + j.val = a + j.val - 1 + 1 by omega]; exact hwf_dist (a + j.val - 1)
      have hdir_zn : dirVec (Q.v j) z ≠ dirVec (Q.v j) (Q.v (Q.next j)) := by
        intro h; apply hzn; rw [dirVec_of_dist_one hdz, dirVec_of_dist_one hdn] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hdir_zp : dirVec (Q.v j) z ≠ dirVec (Q.v j) (Q.v (Q.prev j)) := by
        intro h; apply hzp; rw [dirVec_of_dist_one hdz, dirVec_of_dist_one hdp] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hlt_in := (right_sector_iff_ccw_from_in (dirVec_unit (Q.v_ne_next j))
        (dirVec_unit (Q.v_ne_prev j)) (dirVec_unit (fun h => by rw [← h] at hdz; simp at hdz))
        (Q.dirVec_next_ne_prev j) hdir_zn hdir_zp).mp hright
      have hne_j : ((unitNbs X (Q.v j)).erase (Q.v (Q.prev j))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem]
        · have := hdeg (Q.v j) (by rw [hQ_v]; exact hwf_mem _); omega
        · exact Finset.mem_filter.mpr ⟨by rw [hv_prev]; exact hwf_mem _, hdp⟩
      have hle_min := (nextOuterVert_spec hne_j).2.2 z hz hzp
      rw [← hstep_j] at hle_min
      linarith
    -- Helper: ANY unit edge [x, y] in X not equal to an edge of Q has `openSeg x y` disjoint from `Q.boundary`!
    have hopen_disj_Q : ∀ (x y : Plane), x ∈ X → y ∈ X → dist x y = 1 →
        (∀ i : Fin Q.verts.length, ¬ ({x, y} = ({Q.v i, Q.v (Q.next i)} : Set Plane))) →
        Disjoint (openSeg x y) Q.boundary :=
      fun x y hxX hyX hxy hnot_edge =>
        penny_openSeg_disjoint_poly hX Q (fun i => by rw [hQ_v]; exact hwf_mem _) hq_edges
          hxX hyX hxy hnot_edge
    -- Now examine `v := wf a = wf b` (Q.v 0) and `v_next := wf (b + 1)`:
    set v := wf a
    set v_next := wf (b + 1)
    have hv_eq0 : Q.v ⟨0, by omega⟩ = v := by rw [hQ_v]; simp [v]
    have hq_next0 : Q.v (Q.next ⟨0, by omega⟩) = wf (a + 1) := by
      have hn : Q.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [SimplePoly.next, hQ_len, Nat.mod_eq_of_lt (show 1 < m by omega)]
      rw [hn, hQ_v]
    have hq_prev0 : Q.v (Q.prev ⟨0, by omega⟩) = wf (b - 1) := by
      have hp : Q.prev ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := by
        ext; simp [SimplePoly.prev, hQ_len, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      rw [hp, hQ_v]; dsimp only; congr 1; omega
    have hvn_step : v_next = nextOuterVert X (wf (b - 1)) v := by
      have := hwf_step (b - 1)
      rw [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega, ← hwa_eq] at this
      exact this
    have hvn_ne_prev : v_next ≠ wf (b - 1) := by
      have hne : ((unitNbs X v).erase (wf (b - 1))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem]
        · have := hdeg v (hwf_mem a); omega
        · exact Finset.mem_filter.mpr
            ⟨hwf_mem (b - 1), by rw [dist_comm, hwa_eq, show b = b - 1 + 1 by omega]; exact hwf_dist (b - 1)⟩
      rw [hvn_step]; exact (nextOuterVert_spec hne).2.1
    have hvn_ne_next : v_next ≠ wf (a + 1) := by
      intro heq
      have heq' : wf (b + 1) = wf (a + 1) := heq
      have hdarts : (outerSigma X)^[a] d0 = (outerSigma X)^[b] d0 := by
        rw [hdart_eq a, hdart_eq b, show wf b = wf a from hwa_eq.symm, heq']
      have := hdart_inj a b (by omega) (by omega) hdarts; omega
    have hdv_next : dist v v_next = 1 := by rw [hwa_eq]; exact hwf_dist b
    -- `v_next` lies strictly in the RIGHT sector of Q at `0`!
    have hvn_right : Q.polyAngle ⟨0, by omega⟩ <
        ccwAngle (dirVec (Q.v ⟨0, by omega⟩) (Q.v (Q.next ⟨0, by omega⟩)))
                 (dirVec (Q.v ⟨0, by omega⟩) v_next) := by
      have hne0 : ((unitNbs X v).erase (wf (b - 1))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem]
        · have := hdeg v (hwf_mem a); omega
        · exact Finset.mem_filter.mpr
            ⟨hwf_mem (b - 1), by rw [dist_comm, hwa_eq, show b = b - 1 + 1 by omega]; exact hwf_dist (b - 1)⟩
      have hdp : dist v (wf (b - 1)) = 1 := by
        rw [hwa_eq, dist_comm, show b = b - 1 + 1 by omega]; exact hwf_dist (b - 1)
      have hwa1_nb : wf (a + 1) ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hwf_mem (a + 1), hwf_dist a⟩
      have hwa1_ne_prev : wf (a + 1) ≠ wf (b - 1) := by
        rw [← hq_next0, ← hq_prev0]; intro h
        exact (Q.prev_ne_next ⟨0, by omega⟩) (Q.v_inj h).symm
      have hlt_in : ccwAngle (dirVec v (wf (b - 1))) (dirVec v v_next) <
          ccwAngle (dirVec v (wf (b - 1))) (dirVec v (wf (a + 1))) := by
        rw [hvn_step]
        exact nextOuterVert_strict hdp hne0 hwa1_nb hwa1_ne_prev (by rw [← hvn_step]; exact hvn_ne_next.symm)
      have hdir_zn : dirVec v v_next ≠ dirVec v (wf (a + 1)) := by
        intro h; apply hvn_ne_next; rw [dirVec_of_dist_one hdv_next, dirVec_of_dist_one (hwf_dist a)] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hdir_zp : dirVec v v_next ≠ dirVec v (wf (b - 1)) := by
        intro h; apply hvn_ne_prev; rw [dirVec_of_dist_one hdv_next, dirVec_of_dist_one hdp] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hiff := right_sector_iff_ccw_from_in
        (dirVec_unit (by rw [← hv_eq0, ← hq_next0]; exact Q.v_ne_next ⟨0, by omega⟩))
        (dirVec_unit (by rw [← hv_eq0, ← hq_prev0]; exact Q.v_ne_prev ⟨0, by omega⟩))
        (dirVec_unit (dist_ne_zero.mp (by rw [hdv_next]; norm_num)))
        (by rw [← hv_eq0, ← hq_next0, ← hq_prev0]; exact Q.dirVec_next_ne_prev ⟨0, by omega⟩)
        hdir_zn hdir_zp
      simpa only [SimplePoly.polyAngle, hv_eq0, hq_next0, hq_prev0] using hiff.mpr hlt_in
    -- Therefore every point of `openSeg v v_next` is disjoint from Q.boundary and has `inPoly Q = rightSideVal Q`!
    have hvn_edge_not_Q : ∀ i : Fin Q.verts.length, ¬ ({v, v_next} = ({Q.v i, Q.v (Q.next i)} : Set Plane)) := by
      intro i heq
      have hv_in : v ∈ ({Q.v i, Q.v (Q.next i)} : Set Plane) := by rw [← heq]; simp
      have hvn_in : v_next ∈ ({Q.v i, Q.v (Q.next i)} : Set Plane) := by rw [← heq]; simp
      rcases hv_in with h1 | h1
      · have hi0 : i = ⟨0, by omega⟩ := Q.v_inj (by rw [← h1, hv_eq0])
        rw [hi0] at hvn_in; rcases hvn_in with h2 | h2
        · rw [hv_eq0] at h2; rw [h2, dist_self] at hdv_next; norm_num at hdv_next
        · rw [hq_next0] at h2; exact hvn_ne_next h2
      · have hni0 : Q.next i = ⟨0, by omega⟩ := Q.v_inj (by rw [← h1, hv_eq0])
        have hi_prev : i = Q.prev ⟨0, by omega⟩ := by rw [← hni0, Q.prev_next]
        rw [hni0, hi_prev] at hvn_in; rcases hvn_in with h2 | h2
        · rw [hq_prev0] at h2; exact hvn_ne_prev h2
        · rw [hv_eq0] at h2; rw [h2, dist_self] at hdv_next; norm_num at hdv_next
    have hvn_open_disj : Disjoint (openSeg v v_next) Q.boundary :=
      hopen_disj_Q v v_next (hwf_mem a) (hwf_mem (b + 1)) hdv_next hvn_edge_not_Q
    have hvn_open_inPoly : ∀ z ∈ openSeg v v_next, inPoly Q z = rightSideVal Q := by
      obtain ⟨δ0, hδ0, _, _, hclear0⟩ := vertex_clearance Q ⟨0, by omega⟩
      set r := min (δ0 / 2) (1 / 2)
      have hr0 : 0 < r := lt_min (half_pos hδ0) (by norm_num)
      have hr_δ : r < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr_1 : r < dist v v_next := by rw [hdv_next]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      set z0 := v + r • dirVec v v_next
      have hz0_open : z0 ∈ openSeg v v_next := add_smul_dirVec_mem_openSeg hr0 hr_1
      have hz0_val : inPoly Q z0 = rightSideVal Q := by
        have h1 := inPoly_eq_rightValAt Q ⟨0, by omega⟩ hδ0 hclear0
          (dirVec_unit (dist_ne_zero.mp (by rw [hdv_next]; norm_num))) hr0 hr_δ
          (by simpa only [hv_eq0] using hvn_right)
        rw [rightValAt_eq_rightSideVal, hv_eq0] at h1; exact h1
      intro z hz
      rw [inPoly_eq_mid_of_openSeg hvn_open_disj hz, ← inPoly_eq_mid_of_openSeg hvn_open_disj hz0_open, hz0_val]
    -- Helper: NO unit edge `[w_in, Q.v j]` (`1 ≤ j.val`, not an edge of Q) can have `openSeg w_in (Q.v j)`
    -- with `inPoly Q = rightSideVal Q`!
    have hno_right_entry : ∀ (j : Fin Q.verts.length), 1 ≤ j.val → ∀ (w_in : Plane),
        w_in ∈ X → dist w_in (Q.v j) = 1 →
        w_in ≠ Q.v (Q.next j) → w_in ≠ Q.v (Q.prev j) →
        Disjoint (openSeg w_in (Q.v j)) Q.boundary →
        (∀ z ∈ openSeg w_in (Q.v j), inPoly Q z = rightSideVal Q) → False := by
      intro j hj1 w_in hwX hdw hwn hwp hdisj_e hval_e
      have hwnb : w_in ∈ unitNbs X (Q.v j) := Finset.mem_filter.mpr ⟨hwX, by rw [dist_comm]; exact hdw⟩
      have hne_w : Q.v j ≠ w_in := (dist_ne_zero.mp (by rw [hdw]; norm_num)).symm
      have hdw' : dist (Q.v j) w_in = 1 := by rwa [dist_comm]
      have hdn : dist (Q.v j) (Q.v (Q.next j)) = 1 := hQ_edge j
      have hdp : dist (Q.v j) (Q.v (Q.prev j)) = 1 := by
        have := hQ_edge (Q.prev j); rwa [Q.next_prev, dist_comm] at this
      have hdir_ne_n : dirVec (Q.v j) w_in ≠ dirVec (Q.v j) (Q.v (Q.next j)) := by
        intro h; apply hwn; rw [dirVec_of_dist_one hdw', dirVec_of_dist_one hdn] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hdir_ne_p : dirVec (Q.v j) w_in ≠ dirVec (Q.v j) (Q.v (Q.prev j)) := by
        intro h; apply hwp; rw [dirVec_of_dist_one hdw', dirVec_of_dist_one hdp] at h
        ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
      have hpos_ang : 0 < ccwAngle (dirVec (Q.v j) (Q.v (Q.next j))) (dirVec (Q.v j) w_in) :=
        ccwAngle_pos_of_ne (dirVec_unit (Q.v_ne_next j)) (dirVec_unit hne_w) hdir_ne_n.symm
      have hne_ang : ccwAngle (dirVec (Q.v j) (Q.v (Q.next j))) (dirVec (Q.v j) w_in) ≠ Q.polyAngle j := by
        intro heq; exact hdir_ne_p (unit_eq_of_ccwAngle_eq (dirVec_unit (Q.v_ne_next j))
          (dirVec_unit hne_w) (dirVec_unit (Q.v_ne_prev j)) heq)
      have hlt_ang : ccwAngle (dirVec (Q.v j) (Q.v (Q.next j))) (dirVec (Q.v j) w_in) < Q.polyAngle j := by
        rcases lt_or_gt_of_ne hne_ang with hlt | hgt
        · exact hlt
        · exact False.elim (hno_right_internal j hj1 w_in hwnb hwn hwp hgt)
      obtain ⟨δj, hδj, _, _, hclearj⟩ := vertex_clearance Q j
      set r := min (δj / 2) (1 / 2)
      have hr0 : 0 < r := lt_min (half_pos hδj) (by norm_num)
      set zj := Q.v j + r • dirVec (Q.v j) w_in
      have hzj_open : zj ∈ openSeg w_in (Q.v j) := by
        rw [openSeg_symm]
        exact add_smul_dirVec_mem_openSeg hr0 (by rw [hdw']; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      have hL := inPoly_eq_leftValAt Q j hδj hclearj (dirVec_unit hne_w) hr0
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)) ⟨hpos_ang, hlt_ang⟩
      rw [leftValAt_eq_leftSideVal, hval_e zj hzj_open, rightSideVal_eq_not_leftSideVal] at hL
      cases h : leftSideVal Q <;> rw [h] at hL <;> simp at hL
    -- First check: `v_next ∉ Q.verts`!
    have hvn_not_Q : v_next ∉ Q.verts := by
      intro hmem
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      have hjv : Q.v j = v_next := hj
      have hj1 : 1 ≤ j.val := by
        by_contra h0; push Not at h0
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj0, hv_eq0] at hjv; rw [hjv, dist_self] at hdv_next; norm_num at hdv_next
      have hne_jn : v ≠ Q.v (Q.next j) := by
        intro h; have hnj0 : Q.next j = ⟨0, by omega⟩ := Q.v_inj (by rw [← h, hv_eq0])
        have hjp : j = Q.prev ⟨0, by omega⟩ := by rw [← hnj0, Q.prev_next]
        rw [hjp, hq_prev0] at hjv; exact hvn_ne_prev hjv.symm
      have hne_jp : v ≠ Q.v (Q.prev j) := by
        intro h; have hpj0 : Q.prev j = ⟨0, by omega⟩ := Q.v_inj (by rw [← h, hv_eq0])
        have hjn : j = Q.next ⟨0, by omega⟩ := by rw [← hpj0, Q.next_prev]
        rw [hjn, hq_next0] at hjv; exact hvn_ne_next hjv.symm
      exact hno_right_entry j hj1 v (hwf_mem a) (by rw [hjv]; exact hdv_next)
        hne_jn hne_jp (by rw [hjv]; exact hvn_open_disj) (by rw [hjv]; exact hvn_open_inPoly)
    -- Now `v_next ∉ Q.boundary`, so `inPoly Q v_next = rightSideVal Q`!
    have hvn_not_bd : v_next ∉ Q.boundary := by
      intro hbd
      obtain ⟨i, hmem_i⟩ := Set.mem_iUnion.mp hbd
      rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hmem_i with h1 | h2 | ho
      · exact hvn_not_Q (h1 ▸ List.get_mem Q.verts i)
      · exact hvn_not_Q (h2 ▸ List.get_mem Q.verts (Q.next i))
      · have hne_u : v_next ≠ Q.v i := fun h => hvn_not_Q (h ▸ List.get_mem Q.verts i)
        have hdu : 1 ≤ dist v_next (Q.v i) := hX (hwf_mem (b + 1)) (by rw [hQ_v]; exact hwf_mem _) hne_u
        rcases ho with ⟨r, hr0, hr1, hr_eq⟩
        have hdist_u : dist v_next (Q.v i) = r := by
          have : v_next - Q.v i = r • (Q.v (Q.next i) - Q.v i) := by
            rw [hr_eq]; ext c; simp; ring
          rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (le_of_lt hr0), ← dist_eq_norm, dist_comm, hQ_edge i, mul_one]
        linarith
    have hvn_inPoly : inPoly Q v_next = rightSideVal Q := by
      set mid := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v_next
      have hmid_open : mid ∈ openSeg v v_next :=
        ⟨1 / 2, by norm_num, by norm_num, by ext c; simp only [mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
      rw [← hvn_open_inPoly mid hmid_open]
      apply inPoly_segment_inv Q
      rw [Set.disjoint_left]
      intro y ⟨lam, hl0, hl1, hy⟩
      rcases eq_or_lt_of_le hl0 with rfl | hl0'
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy; rwa [hy]
      · apply Set.disjoint_left.mp hvn_open_disj
        refine ⟨1 - lam / 2, by linarith, by linarith, ?_⟩
        rw [hy]; ext c; simp only [mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    -- Apply 2-connectivity (`h2conn`) in `X \ {v}` from `v_next` to `wf (a + 1) = Q.v 1`!
    have hvn_ne_v : v_next ≠ v := (dist_ne_zero.mp (by rw [hdv_next]; norm_num)).symm
    have hwa1_ne_v : wf (a + 1) ≠ v := (dist_ne_zero.mp (by rw [hwf_dist a]; norm_num)).symm
    obtain ⟨walk, hw_head, hw_last, hw_valid, hw_chain⟩ :=
      h2conn v (hwf_mem a) v_next (hwf_mem (b + 1)) (wf (a + 1)) (hwf_mem (a + 1)) hvn_ne_v hwa1_ne_v
    -- Induct along `walk` to find the first step from `x ∉ Q.verts` (with `inPoly Q x = rightSideVal Q`) into `y ∈ Q.verts`!
    have hwalk_contra : ∀ (p : List Plane) (x : Plane),
        p.head? = some x → p.getLast? = some (wf (a + 1)) →
        (∀ u ∈ p, u ∈ X ∧ u ≠ v) → p.IsChain (fun u w => dist u w = 1) →
        x ∉ Q.verts → inPoly Q x = rightSideVal Q → False := by
      intro p; induction p with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro x hhd hlast hval hch hx_not hx_in
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hd
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact hx_not (by rw [hlast, ← hq_next0]; exact List.get_mem Q.verts _)
        | cons nxt rest =>
          have hch' := List.isChain_cons_cons.mp hch
          have hdxn : dist x nxt = 1 := hch'.1
          have hxX : x ∈ X := (hval x (List.mem_cons_self ..)).1
          have hnxt_val : nxt ∈ X ∧ nxt ≠ v := hval nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hnot_Q_edge : ∀ i : Fin Q.verts.length, ¬ ({x, nxt} = ({Q.v i, Q.v (Q.next i)} : Set Plane)) := by
            intro i heq
            have hx_in' : x ∈ ({Q.v i, Q.v (Q.next i)} : Set Plane) := by rw [← heq]; simp
            rcases hx_in' with h1 | h1
            · exact hx_not (h1 ▸ List.get_mem Q.verts i)
            · exact hx_not (h1 ▸ List.get_mem Q.verts (Q.next i))
          have hopen_xn : Disjoint (openSeg x nxt) Q.boundary :=
            hopen_disj_Q x nxt hxX hnxt_val.1 hdxn hnot_Q_edge
          have hx_not_bd : x ∉ Q.boundary := by
            intro hbd; obtain ⟨i, hmem_i⟩ := Set.mem_iUnion.mp hbd
            rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hmem_i with h1 | h2 | ho
            · exact hx_not (h1 ▸ List.get_mem Q.verts i)
            · exact hx_not (h2 ▸ List.get_mem Q.verts (Q.next i))
            · have hne_u : x ≠ Q.v i := fun h => hx_not (h ▸ List.get_mem Q.verts i)
              have hdu : 1 ≤ dist x (Q.v i) := hX hxX (by rw [hQ_v]; exact hwf_mem _) hne_u
              rcases ho with ⟨r, hr0, hr1, hr_eq⟩
              have hdist_u : dist x (Q.v i) = r := by
                have : x - Q.v i = r • (Q.v (Q.next i) - Q.v i) := by rw [hr_eq]; ext c; simp; ring
                rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (le_of_lt hr0), ← dist_eq_norm, dist_comm, hQ_edge i, mul_one]
              linarith
          have hopen_val : ∀ z ∈ openSeg x nxt, inPoly Q z = rightSideVal Q := by
            intro z ⟨rz, hrz0, hrz1, hrz⟩
            rw [← hx_in]
            apply inPoly_segment_inv Q
            rw [Set.disjoint_left]
            intro y ⟨lam, hl0, hl1, hy⟩
            rcases eq_or_lt_of_le hl1 with rfl | hl1'
            · simp only [sub_self, zero_smul, one_smul, zero_add] at hy; rwa [hy]
            · apply Set.disjoint_left.mp hopen_xn
              refine ⟨(1 - lam) * rz, mul_pos (sub_pos.mpr hl1') hrz0,
                by have := mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 by linarith) (le_of_lt hrz0); linarith, ?_⟩
              rw [hy, hrz]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          by_cases hnxt_Q : nxt ∈ Q.verts
          · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hnxt_Q
            have hj_eq : Q.v j = nxt := hj
            have hj1 : 1 ≤ j.val := by
              by_contra h0; push Not at h0
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hj0, hv_eq0] at hj_eq; exact hnxt_val.2 hj_eq.symm
            have hne_jn : x ≠ Q.v (Q.next j) := fun h => hx_not (h ▸ List.get_mem Q.verts _)
            have hne_jp : x ≠ Q.v (Q.prev j) := fun h => hx_not (h ▸ List.get_mem Q.verts _)
            exact hno_right_entry j hj1 x hxX (by rw [hj_eq]; exact hdxn) hne_jn hne_jp
              (by rw [hj_eq]; exact hopen_xn) (by rw [hj_eq]; exact hopen_val)
          · -- `nxt ∉ Q.verts`, so `inPoly Q nxt = rightSideVal Q` and continue induction!
            have hnxt_not_bd : nxt ∉ Q.boundary := by
              intro hbd; obtain ⟨i, hmem_i⟩ := Set.mem_iUnion.mp hbd
              rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hmem_i with h1 | h2 | ho
              · exact hnxt_Q (h1 ▸ List.get_mem Q.verts i)
              · exact hnxt_Q (h2 ▸ List.get_mem Q.verts (Q.next i))
              · have hne_u : nxt ≠ Q.v i := fun h => hnxt_Q (h ▸ List.get_mem Q.verts i)
                have hdu : 1 ≤ dist nxt (Q.v i) := hX hnxt_val.1 (by rw [hQ_v]; exact hwf_mem _) hne_u
                rcases ho with ⟨r, hr0, hr1, hr_eq⟩
                have hdist_u : dist nxt (Q.v i) = r := by
                  have : nxt - Q.v i = r • (Q.v (Q.next i) - Q.v i) := by rw [hr_eq]; ext c; simp; ring
                  rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (le_of_lt hr0), ← dist_eq_norm, dist_comm, hQ_edge i, mul_one]
                linarith
            have hnxt_in : inPoly Q nxt = rightSideVal Q := by
              rw [← hx_in]
              apply inPoly_segment_inv Q
              rw [Set.disjoint_left]
              intro y hy
              rcases mem_closedSeg_iff_endpoints_or_openSeg.mp hy with rfl | rfl | ho
              · exact hnxt_not_bd
              · exact hx_not_bd
              · rw [openSeg_symm] at ho; exact Set.disjoint_left.mp hopen_xn ho
            exact ih nxt rfl (by simpa [List.getLast?_cons] using hlast)
              (fun u hu => hval u (List.mem_cons_of_mem _ hu)) hch'.2 hnxt_Q hnxt_in
    exact hwalk_contra walk v_next hw_head hw_last hw_valid hw_chain hvn_not_Q hvn_inPoly
  -- Step 4: Build `C : SimplePoly` from `cVerts` and verify `(O0)–(O3)`!
  have hc_len : cVerts.length = t := by simp [cVerts]
  have hc_edges : ∀ i : Fin cVerts.length,
      dist (cVerts.get i) (cVerts.get ⟨(i.val + 1) % cVerts.length, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro i
    have hi : i.val < t := by simpa [cVerts] using i.isLt
    simp only [cVerts, List.get_eq_getElem, List.getElem_map, List.getElem_range, hc_len]
    by_cases hl : i.val + 1 = t
    · have h0 : wf 0 = wf (i.val + 1) := by rw [hl, ← hwf_mod 0, zero_add]
      rw [hl, Nat.mod_self, h0]; exact hwf_dist i.val
    · rw [Nat.mod_eq_of_lt (by omega)]; exact hwf_dist i.val
  let C : SimplePoly := pennyCycleToPoly hX cVerts (by omega) hcVerts_nodup
    (fun p hp => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; exact hwf_mem r) hc_edges
  have hC_len : C.verts.length = t := hc_len
  have hC_v : ∀ i : Fin C.verts.length, C.v i = wf i.val := fun i => by
    have h1 : C.v i = cVerts[i.val]'(by omega) := rfl
    rw [h1]; simp only [cVerts, List.getElem_map, List.getElem_range]
  have hC_edge : ∀ i : Fin C.verts.length, dist (C.v i) (C.v (C.next i)) = 1 := hc_edges
  -- (O1): `C.v 0 = v0` is lex-min with `C.polyAngle 0 < π`, hence `leftSideVal C = true` and `angleSum C = (t - 2) * π`!
  have hC_v0 : C.v ⟨0, by omega⟩ = v0 := by rw [hC_v]; exact hwf_0
  have hC_v1 : C.v (C.next ⟨0, by omega⟩) = v1 := by
    have hn : C.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [SimplePoly.next, hC_len, Nat.mod_eq_of_lt (show 1 < t by omega)]
    rw [hn, hC_v]; exact hwf_1
  have hC_vlast : C.v (C.prev ⟨0, by omega⟩) = vlast := by
    have hp : C.prev ⟨0, by omega⟩ = ⟨t - 1, by omega⟩ := by
      ext; simp [SimplePoly.prev, hC_len, Nat.mod_eq_of_lt (show t - 1 < t by omega)]
    rw [hp, hC_v]; exact hwf_last
  have hC_lex : ∀ j : Fin C.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (C.v ⟨0, by omega⟩) (C.v j) := by
    intro j hj
    rw [hC_v0, hC_v]
    exact hv0_lex (wf j.val) (hwf_mem j.val) (fun heq => hj (C.v_inj (by rw [hC_v0, hC_v, heq])))
  have hC_ang0_lt_pi : C.polyAngle ⟨0, by omega⟩ < Real.pi := by
    simp only [SimplePoly.polyAngle, hC_v0, hC_v1, hC_vlast]
    have hd1 : dist v0 v1 = 1 := (Finset.mem_filter.mp hv1_nb).2
    have hdl : dist v0 vlast = 1 := (Finset.mem_filter.mp hvlast_nb).2
    have h1 := hccw_wW_range v1 hv1_nb
    have h2 := hccw_wW_range vlast hvlast_nb
    have hle : ccwAngle wW (dirVec v0 v1) ≤ ccwAngle wW (dirVec v0 vlast) := hvlast_max v1 hv1_nb
    have hadd := ccwAngle_add hwW_u (dirVec_unit (fun h => by rw [← h] at hd1; simp at hd1))
      (dirVec_unit (fun h => by rw [← h] at hdl; simp at hdl)) hle
    linarith
  have hC_left : leftSideVal C = true := (lexMin_angle_ne_pi_and_leftSideVal C hC_lex).2.mpr hC_ang0_lt_pi
  have hC_sum : angleSum C = ((C.verts.length : ℝ) - 2) * Real.pi :=
    polygon_angle_sum_of_leftSideVal_true C hC_left
  -- Helper: `C.v (C.next i) = nextOuterVert X (C.v (C.prev i)) (C.v i)` for ALL `i`!
  have hC_step : ∀ i : Fin C.verts.length, C.v (C.next i) = nextOuterVert X (C.v (C.prev i)) (C.v i) := by
    intro i
    have hi : i.val < t := by omega
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hC_v0, hC_v1, hC_vlast]
      exact (congrArg Prod.snd hsigma_close).symm
    · have hp : C.prev i = ⟨i.val - 1, by omega⟩ := by
        ext; simp only [SimplePoly.prev, hC_len]
        rw [show i.val + t - 1 = (i.val - 1) + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnv : C.v (C.next i) = wf (i.val + 1) := by
        by_cases hl : i.val + 1 = t
        · have hn : C.next i = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hC_len, hl]
          rw [hn, hC_v]; dsimp only; rw [hl, ← zero_add t, hwf_mod 0]
        · have hn : C.next i = ⟨i.val + 1, by omega⟩ := by
            ext; simp [SimplePoly.next, hC_len, Nat.mod_eq_of_lt (show i.val + 1 < t by omega)]
          rw [hn, hC_v]
      rw [hnv, hp, hC_v, hC_v]
      have := hwf_step (i.val - 1)
      rw [show i.val - 1 + 2 = i.val + 1 by omega, show i.val - 1 + 1 = i.val by omega] at this
      exact this
  -- (O2): Every `z ∈ unitNbs X (C.v i)` satisfies `ccwAngle uout uz ≤ C.polyAngle i`!
  have hO2 : ∀ (i : Fin C.verts.length) (z : Plane), z ∈ unitNbs X (C.v i) →
      ccwAngle (dirVec (C.v i) (C.v (C.next i))) (dirVec (C.v i) z) ≤ C.polyAngle i := by
    intro i z hz
    by_cases hzn : z = C.v (C.next i)
    · subst hzn; rw [ccwAngle_self]; exact le_of_lt (C.polyAngle_mem_Ioo i).1
    · by_cases hzp : z = C.v (C.prev i)
      · subst hzp; exact le_refl _
      · by_contra hgt; push Not at hgt
        have hdz : dist (C.v i) z = 1 := (Finset.mem_filter.mp hz).2
        have hdn : dist (C.v i) (C.v (C.next i)) = 1 := hC_edge i
        have hdp : dist (C.v i) (C.v (C.prev i)) = 1 := by
          have := hC_edge (C.prev i); rwa [C.next_prev, dist_comm] at this
        have hdir_zn : dirVec (C.v i) z ≠ dirVec (C.v i) (C.v (C.next i)) := by
          intro h; apply hzn; rw [dirVec_of_dist_one hdz, dirVec_of_dist_one hdn] at h
          ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
        have hdir_zp : dirVec (C.v i) z ≠ dirVec (C.v i) (C.v (C.prev i)) := by
          intro h; apply hzp; rw [dirVec_of_dist_one hdz, dirVec_of_dist_one hdp] at h
          ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
        have hlt_in := (right_sector_iff_ccw_from_in (dirVec_unit (C.v_ne_next i))
          (dirVec_unit (C.v_ne_prev i)) (dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num)))
          (C.dirVec_next_ne_prev i) hdir_zn hdir_zp).mp hgt
        have hne_i : ((unitNbs X (C.v i)).erase (C.v (C.prev i))).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem]
          · have := hdeg (C.v i) (by rw [hC_v]; exact hwf_mem _); omega
          · exact Finset.mem_filter.mpr ⟨by rw [hC_v]; exact hwf_mem _, hdp⟩
        have hle_min := (nextOuterVert_spec hne_i).2.2 z hz hzp
        rw [← hC_step i] at hle_min
        linarith
  -- (O3): `qExt (C.v i) (C.v (C.next i)) ∉ X`!
  have hO3 : ∀ i : Fin C.verts.length, qExt (C.v i) (C.v (C.next i)) ∉ X := by
    intro i hqX
    set u := C.v i; set v := C.v (C.next i); set q := qExt u v
    have huv : dist u v = 1 := hC_edge i
    have hqd := qExt_dists huv
    -- Helper: for ANY dart `(a, b)` in X with `qExt a b ∈ X`, `nextOuterVert X a b = qExt a b`!
    have hnext_qExt : ∀ (a b : Plane), a ∈ X → b ∈ X → dist a b = 1 → qExt a b ∈ X →
        nextOuterVert X a b = qExt a b := by
      intro a b haX hbX hab hqbX
      have hqd' := qExt_dists hab
      have hne_b : ((unitNbs X b).erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem]
        · have := hdeg b hbX; omega
        · exact Finset.mem_filter.mpr ⟨haX, by rwa [dist_comm]⟩
      have hq_ne_a : qExt a b ≠ a := (dist_ne_zero.mp (by rw [hqd'.1]; norm_num)).symm
      have hq_nb : qExt a b ∈ unitNbs X b := Finset.mem_filter.mpr ⟨hqbX, hqd'.2⟩
      by_contra hne_w
      have hsp := nextOuterVert_spec hne_b
      have hlt := nextOuterVert_strict (by rwa [dist_comm]) hne_b hq_nb hq_ne_a (Ne.symm hne_w)
      rw [qExt_ccwAngle_at_v hab] at hlt
      have hw_nb := Finset.mem_filter.mp hsp.1
      have hge := (ccwAngle_unit_nb_bounds (by rwa [dist_comm]) hw_nb.2 (hX haX hw_nb.1 hsp.2.1.symm)).1
      linarith
    have huX : u ∈ X := by rw [show u = C.v i from rfl, hC_v]; exact hwf_mem _
    have hvX : v ∈ X := by rw [show v = C.v (C.next i) from rfl, hC_v]; exact hwf_mem _
    have h1 : outerSigma X (u, v) = (v, q) := by
      unfold outerSigma; congr 1; exact hnext_qExt u v huX hvX huv hqX
    have h2 : outerSigma X (v, q) = (q, u) := by
      unfold outerSigma; congr 1; rw [← qExt_cyclic (u := u) (v := v)]
      exact hnext_qExt v q hvX hqX hqd.2 (by rwa [qExt_cyclic])
    have h3 : outerSigma X (q, u) = (u, v) := by
      unfold outerSigma; congr 1
      have hqqu : qExt q u = v := by
        have h1' := qExt_cyclic (u := v) (v := q)
        rwa [qExt_cyclic (u := u) (v := v)] at h1'
      rw [← hqqu]; exact hnext_qExt q u hqX huX (by rw [dist_comm]; exact hqd.1) (by rwa [hqqu])
    -- Hence `outerSigma^[3] (u, v) = (u, v)` and `(u, v) = outerSigma^[i.val] d0`, forcing `t = 3`!
    have huv_iter : (outerSigma X)^[i.val] d0 = (u, v) := by
      rw [hdart_eq i.val]; apply Prod.ext
      · exact (hC_v i).symm
      · change wf (i.val + 1) = C.v (C.next i)
        by_cases hl : i.val + 1 = t
        · have hn : C.next i = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hC_len, hl]
          rw [hn, hC_v]; dsimp only; rw [hl, ← zero_add t, hwf_mod 0]
        · have hn : C.next i = ⟨i.val + 1, by omega⟩ := by
            ext; simp [SimplePoly.next, hC_len, Nat.mod_eq_of_lt (show i.val + 1 < t by omega)]
          rw [hn, hC_v]
    have h3_uv : (outerSigma X)^[3] (u, v) = (u, v) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3]
    have h3_d0 : (outerSigma X)^[3] d0 = d0 := by
      have hcancel : ∀ (k : ℕ) {x y : Plane × Plane}, x ∈ dartSet X → y ∈ dartSet X →
          (outerSigma X)^[k] x = (outerSigma X)^[k] y → x = y := by
        intro k; induction k with
        | zero => intro x y _ _ h; exact h
        | succ k ih =>
          intro x y hx hy h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          have hmx : ∀ m, (outerSigma X)^[m] x ∈ dartSet X := by
            intro m; induction m with | zero => exact hx | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
          have hmy : ∀ m, (outerSigma X)^[m] y ∈ dartSet X := by
            intro m; induction m with | zero => exact hy | succ r ir => rw [Function.iterate_succ_apply']; exact outerSigma_mem hdeg2 ir
          exact ih hx hy (outerSigma_injOn hdeg2 (hmx k) (hmy k) h)
      apply hcancel i.val (hiter_mem 3) hd0_mem
      rw [← Function.iterate_add_apply, add_comm i.val 3, Function.iterate_add_apply, huv_iter, h3_uv]
    have ht_eq3 : t = 3 := le_antisymm (Nat.find_min' hex_per ⟨by omega, h3_d0⟩) ht_ge3
    -- At every vertex `j` of C, `C.polyAngle j = 5π/3` (since `ccwAngle (dirVec (C.v j) (C.v (C.prev j))) (dirVec (C.v j) (C.v (C.next j))) = π/3`)!
    -- Specifically, `C.v (C.next (C.next i)) = q`, so all 3 angles of the CW equilateral triangle `(u, v, q)` are `5π/3`,
    -- giving `angleSum C = 5π ≠ π = (3 - 2)π`!
    have hall_ang : ∀ j : Fin C.verts.length, C.polyAngle j = 5 * Real.pi / 3 := by
      intro j
      -- `(C.v (C.prev j), C.v j)` is one of `(u, v), (v, q), (q, u)`, so `C.v (C.next j) = qExt (C.v (C.prev j)) (C.v j)`!
      have hpair_mem : (C.v (C.prev j), C.v j) ∈ ({(u, v), (v, q), (q, u)} : Set (Plane × Plane)) := by
        have hiter_j : (outerSigma X)^[(C.prev j).val] d0 = (C.v (C.prev j), C.v j) := by
          rw [hdart_eq (C.prev j).val]; apply Prod.ext
          · exact (hC_v (C.prev j)).symm
          · have hnv_p : C.v (C.next (C.prev j)) = wf ((C.prev j).val + 1) := by
              by_cases hl : (C.prev j).val + 1 = t
              · have hn : C.next (C.prev j) = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hC_len, hl]
                rw [hn, hC_v]; dsimp only; rw [hl, ← zero_add t, hwf_mod 0]
              · have hn : C.next (C.prev j) = ⟨(C.prev j).val + 1, by omega⟩ := by
                  ext; simp [SimplePoly.next, hC_len, Nat.mod_eq_of_lt (show (C.prev j).val + 1 < t by omega)]
                rw [hn, hC_v]
            rw [C.next_prev] at hnv_p; exact hnv_p.symm
        -- Since `t = 3`, `(C.prev j).val` is `i.val`, `(i.val + 1) % 3`, or `(i.val + 2) % 3`!
        have hr : ∃ r < 3, ((outerSigma X)^[r] (u, v)) = (C.v (C.prev j), C.v j) := by
          set r := ((C.prev j).val + 3 - i.val) % 3
          refine ⟨r, Nat.mod_lt _ (by omega), ?_⟩
          rw [← huv_iter, ← Function.iterate_add_apply]
          have hmod3 : ∀ n, (outerSigma X)^[n] d0 = (outerSigma X)^[n % 3] d0 := by
            intro n
            have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
            conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
            have h3k : ∀ k, (outerSigma X)^[3 * k] d0 = d0 := by
              intro k; induction k with
              | zero => rfl
              | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by omega, Function.iterate_add_apply, ih, h3_d0]
            rw [h3k]
          rw [hmod3, ← hiter_j, hmod3]; congr 1
          have hi3 : i.val < 3 := by omega
          have hp3 : (C.prev j).val < 3 := by omega
          dsimp only [r]; omega
        obtain ⟨r, hr3, hreq⟩ := hr
        rw [← hreq]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
        · left; rfl
        · right; left; simpa using h1
        · right; right
          show outerSigma X (outerSigma X (u, v)) = (q, u)
          rw [h1, h2]
      have hq_next : C.v (C.next j) = qExt (C.v (C.prev j)) (C.v j) := by
        have hstep := hC_step j
        rcases hpair_mem with h | h | h
        · have ha : C.v (C.prev j) = u := congrArg Prod.fst h
          have hb : C.v j = v := congrArg Prod.snd h
          rw [hstep, ha, hb]; exact congrArg Prod.snd h1
        · have ha : C.v (C.prev j) = v := congrArg Prod.fst h
          have hb : C.v j = q := congrArg Prod.snd h
          rw [hstep, ha, hb, qExt_cyclic]; exact congrArg Prod.snd h2
        · have ha : C.v (C.prev j) = q := congrArg Prod.fst h
          have hb : C.v j = u := congrArg Prod.snd h
          have hqqu : qExt q u = v := by
            have h1' := qExt_cyclic (u := v) (v := q); rwa [qExt_cyclic (u := u) (v := v)] at h1'
          rw [hstep, ha, hb, hqqu]; exact congrArg Prod.snd h3
      have hdp : dist (C.v (C.prev j)) (C.v j) = 1 := by
        have := hC_edge (C.prev j); rwa [C.next_prev] at this
      have hang_rev : ccwAngle (dirVec (C.v j) (C.v (C.prev j))) (dirVec (C.v j) (C.v (C.next j))) = Real.pi / 3 := by
        rw [hq_next]; exact qExt_ccwAngle_at_v hdp
      have hsym := ccwAngle_add_symm (dirVec_unit (C.v_ne_next j)) (dirVec_unit (C.v_ne_prev j))
        (C.dirVec_next_ne_prev j)
      change ccwAngle (dirVec (C.v j) (C.v (C.next j))) (dirVec (C.v j) (C.v (C.prev j))) = 5 * Real.pi / 3
      linarith
    have hsum5 : angleSum C = 5 * Real.pi := by
      unfold angleSum
      calc ∑ j : Fin C.verts.length, C.polyAngle j
          = ∑ _j : Fin C.verts.length, (5 * Real.pi / 3) := Finset.sum_congr rfl (fun j _ => hall_ang j)
        _ = (C.verts.length : ℝ) * (5 * Real.pi / 3) := by simp
        _ = 5 * Real.pi := by rw [hC_len, ht_eq3]; push_cast; ring
    rw [hsum5, hC_len, ht_eq3] at hC_sum
    push_cast at hC_sum
    linarith [Real.pi_pos]
  exact ⟨{
    poly := C
    mem_X := fun i => by rw [hC_v]; exact hwf_mem i.val
    edge_dist_one := hc_edges
    left_true := hC_left
    angle_sum := hC_sum
    nb_in_sector := hO2
    qExt_not_mem := hO3
  }⟩

/-! ## Section 5.3: Vertex Angle Lower Bound & Zero-Subgraph Chord Curvature Bound -/

/-- Rotate a unit vector `u` by `-unitAngle e₀` so `e₀ ↦ (1, 0)` and `unitAngle (rotBack e₀ u) = ccwAngle e₀ u`! -/
noncomputable def rotBack (e₀ u : Plane) : Plane :=
  !₂[e₀ 0 * u 0 + e₀ 1 * u 1, -(e₀ 1) * u 0 + e₀ 0 * u 1]

lemma rotBack_unit {e₀ u : Plane} (he : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    (rotBack e₀ u) 0 ^ 2 + (rotBack e₀ u) 1 ^ 2 = 1 := by
  simp only [rotBack]
  change (e₀ 0 * u 0 + e₀ 1 * u 1) ^ 2 + (-(e₀ 1) * u 0 + e₀ 0 * u 1) ^ 2 = 1
  linear_combination (u 0 ^ 2 + u 1 ^ 2) * he + hu

lemma rotBack_dist {e₀ u v : Plane} (he : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) :
    dist (rotBack e₀ u) (rotBack e₀ v) = dist u v := by
  have hsq : dist (rotBack e₀ u) (rotBack e₀ v) ^ 2 = dist u v ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]; simp only [rotBack]
    change ((e₀ 0 * u 0 + e₀ 1 * u 1) - (e₀ 0 * v 0 + e₀ 1 * v 1)) ^ 2 +
           ((-(e₀ 1) * u 0 + e₀ 0 * u 1) - (-(e₀ 1) * v 0 + e₀ 0 * v 1)) ^ 2 =
           (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
    linear_combination ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * he
  nlinarith [dist_nonneg (x := rotBack e₀ u) (y := rotBack e₀ v), dist_nonneg (x := u) (y := v)]

lemma unitAngle_rotBack {e₀ u : Plane}
    (he : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    unitAngle (rotBack e₀ u) = ccwAngle e₀ u := by
  have hru := rotBack_unit he hu
  have hcos_eq : Real.cos (unitAngle (rotBack e₀ u)) = Real.cos (ccwAngle e₀ u) := by
    rw [cos_unitAngle hru, cos_ccwAngle he hu]; rfl
  have hsin_eq : Real.sin (unitAngle (rotBack e₀ u)) = Real.sin (ccwAngle e₀ u) := by
    rw [sin_unitAngle hru, sin_ccwAngle he hu]; simp only [rotBack, cross2]
    change -(e₀ 1) * u 0 + e₀ 0 * u 1 = e₀ 0 * u 1 - e₀ 1 * u 0; ring
  have hb1 := unitAngle_mem_Ico hru
  have hb2 := ccwAngle_mem_Ico he hu
  set θ₁ := unitAngle (rotBack e₀ u)
  set θ₂ := ccwAngle e₀ u
  rcases le_or_gt θ₁ Real.pi with h1 | h1 <;> rcases le_or_gt θ₂ Real.pi with h2 | h2
  · exact Real.injOn_cos ⟨hb1.1, h1⟩ ⟨hb2.1, h2⟩ hcos_eq
  · have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨hb1.1, h1⟩
    have hs2 : Real.sin θ₂ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₂ - Real.pi) (by linarith) (by linarith [hb2.2])
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  · have hs1 : Real.sin θ₁ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - Real.pi) (by linarith) (by linarith [hb1.2])
      rw [Real.sin_sub_pi] at this; linarith
    have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_mem_Icc ⟨hb2.1, h2⟩
    linarith
  · have hc_eq : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hcos_eq
    have hinj := Real.injOn_cos ⟨by linarith [hb1.2], by linarith⟩ ⟨by linarith [hb2.2], by linarith⟩ hc_eq
    linarith

/-- **Outer-Boundary Vertex Angle Lower Bound:** At every outer-boundary vertex `i`,
`(deg_X(C.v i) - 1) * (π / 3) ≤ C.polyAngle i`. -/
lemma outer_vertex_angle_ge_deg {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ) * (Real.pi / 3) ≤ C.poly.polyAngle i := by
  set v := C.poly.v i
  set e₀ := dirVec v (C.poly.v (C.poly.next i))
  have he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
  let f : Plane → Plane := fun z => rotBack e₀ (dirVec v z)
  let S : Finset Plane := (unitNbs X v).image f
  have hne : (unitNbs X v).Nonempty :=
    ⟨C.poly.v (C.poly.next i), Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i⟩⟩
  have hinj : Set.InjOn f (unitNbs X v : Set Plane) := by
    intro a ha b hb heq
    have hda : dist v a = 1 := (Finset.mem_filter.mp ha).2
    have hdb : dist v b = 1 := (Finset.mem_filter.mp hb).2
    have hd0 : dist (dirVec v a) (dirVec v b) = 0 := by
      rw [← rotBack_dist he₀]; change dist (f a) (f b) = 0; rw [heq, dist_self]
    have hdir : dirVec v a = dirVec v b := dist_eq_zero.mp hd0
    rw [dirVec_of_dist_one hda, dirVec_of_dist_one hdb] at hdir
    ext c; have := congrArg (fun p : Plane => p c) hdir; simp at this; linarith
  have hScard : S.card = (unitNbs X v).card := Finset.card_image_of_injOn hinj
  have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz : dist v z = 1 := (Finset.mem_filter.mp hz).2
    exact rotBack_unit he₀ (dirVec_unit (fun h => by rw [← h] at hdz; simp at hdz))
  have hSpw : (S : Set Plane).Pairwise (fun u w => 1 ≤ dist u w) := by
    intro u hu w hw huw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    have hab : a ≠ b := fun h => huw (by rw [h])
    have hda : dist v a = 1 := (Finset.mem_filter.mp ha).2
    have hdb : dist v b = 1 := (Finset.mem_filter.mp hb).2
    change 1 ≤ dist (rotBack e₀ (dirVec v a)) (rotBack e₀ (dirVec v b))
    rw [rotBack_dist he₀, dirVec_of_dist_one hda, dirVec_of_dist_one hdb]
    have : dist (a - v) (b - v) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [this]; exact hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hSarc : ∀ u ∈ S, 0 ≤ unitAngle u ∧ unitAngle u ≤ C.poly.polyAngle i := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz : dist v z = 1 := (Finset.mem_filter.mp hz).2
    have huz : (dirVec v z) 0 ^ 2 + (dirVec v z) 1 ^ 2 = 1 :=
      dirVec_unit (fun h => by rw [← h] at hdz; simp at hdz)
    change 0 ≤ unitAngle (rotBack e₀ (dirVec v z)) ∧ unitAngle (rotBack e₀ (dirVec v z)) ≤ C.poly.polyAngle i
    rw [unitAngle_rotBack he₀ huz]
    exact ⟨(ccwAngle_mem_Ico he₀ huz).1, C.nb_in_sector i z hz⟩
  have hpack := unit_circle_arc_packing S (hne.image f) hSunit hSpw hSarc
  rw [hScard, sub_zero] at hpack
  exact hpack

/-- **Zero-Subgraph Chord Curvature Bound:**
Let `C : OuterBoundary X` (`m = C.poly.verts.length`), and suppose a unit-distance chord
connects `C.poly.v a` and `C.poly.v b` (`0 ≤ a < b < m`, `2 ≤ b - a ≤ m - 2`).
Then the sum of `X`-degrees of the `b - a - 1` internal vertices strictly between `a` and `b`
satisfies
`(∑ j ∈ Finset.Ioo a b, (unitNbs X (C.poly.v ⟨j, _⟩)).card) + 2 ≤ 4 * (b - a - 1)`!
Proved purely algebraically from `splitPoly_exists` + Theorem P1 (`polygon_angle_sum_dichotomy`),
with ZERO closed-disk subgraph `H` construction! -/
theorem chord_curvature_bound {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) {a b : ℕ} (ha : a < C.poly.verts.length) (hb : b < C.poly.verts.length)
    (hba2 : 2 ≤ b - a) (hba_m : b - a + 2 ≤ C.poly.verts.length)
    (hchord : dist (C.poly.v ⟨a, ha⟩) (C.poly.v ⟨b, hb⟩) = 1) :
    (∑ j ∈ Finset.Ioo a b, if h : j < C.poly.verts.length then (unitNbs X (C.poly.v ⟨j, h⟩)).card else 0) + 2 ≤
      4 * (b - a - 1) := by
  set m := C.poly.verts.length
  set k := b - a
  have hm4 : 4 ≤ m := by omega
  set R := rotatePoly C.poly a
  have hR_len : R.verts.length = m := List.length_rotate C.poly.verts a
  have hR_L : leftSideVal R = true := by rw [rotatePoly_leftSideVal, C.left_true]
  have hR_sum : angleSum R = ((m : ℝ) - 2) * Real.pi := by rw [rotatePoly_angleSum, C.angle_sum]
  have hR_v_lt : ∀ r : ℕ, (hr : r < m) → (hra : r + a < m) →
      R.v ⟨r, by rw [hR_len]; exact hr⟩ = C.poly.v ⟨r + a, hra⟩ := by
    intro r hr hra; rw [rotatePoly_v]; congr 1; ext; dsimp only; exact Nat.mod_eq_of_lt hra
  have hR_v0 : R.v ⟨0, by omega⟩ = C.poly.v ⟨a, ha⟩ := by
    have := hR_v_lt 0 (by omega) (by omega); simpa using this
  have hR_vk : R.v ⟨k, by omega⟩ = C.poly.v ⟨b, hb⟩ := by
    have := hR_v_lt k (by omega) (by omega); simpa [show k + a = b by omega] using this
  have hR_edge_d : ∀ i : Fin R.verts.length, dist (R.v i) (R.v (R.next i)) = 1 := by
    intro i; rw [rotatePoly_v, rotatePoly_v]
    have hidx : (⟨((R.next i).val + a) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        C.poly.next ⟨(i.val + a) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [SimplePoly.next, hR_len]
      rw [Nat.add_mod ((i.val + 1) % m), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + a) % m), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hidx]; exact C.edge_dist_one _
  have hR_mem : ∀ i : Fin R.verts.length, R.v i ∈ X := fun i => by rw [rotatePoly_v]; exact C.mem_X _
  -- Chord `[R.v 0, R.v k]` has `openSeg` disjoint from `R.boundary`!
  have hdiag_disj : Disjoint (openSeg (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩)) R.boundary := by
    refine penny_openSeg_disjoint_poly hX R hR_mem hR_edge_d
      (hR_mem ⟨0, by omega⟩) (hR_mem ⟨k, by omega⟩) (by rw [hR_v0, hR_vk]; exact hchord) ?_
    intro i heq
    have hx_in : R.v ⟨0, by omega⟩ ∈ ({R.v i, R.v (R.next i)} : Set Plane) := by rw [← heq]; simp
    have hy_in : R.v ⟨k, by omega⟩ ∈ ({R.v i, R.v (R.next i)} : Set Plane) := by rw [← heq]; simp
    rcases hx_in with h1 | h1
    · have hi0 : i = ⟨0, by omega⟩ := R.v_inj h1.symm
      rw [hi0] at hy_in
      rcases hy_in with h2 | h2
      · have := congrArg Fin.val (R.v_inj h2); dsimp only at this; omega
      · have := congrArg Fin.val (R.v_inj h2); simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show 1 < m by omega)] at this; omega
    · have hni0 : R.next i = ⟨0, by omega⟩ := R.v_inj h1.symm
      have hip : i = R.prev ⟨0, by omega⟩ := by rw [← hni0, R.prev_next]
      rw [hni0, hip] at hy_in
      rcases hy_in with h2 | h2
      · have := congrArg Fin.val (R.v_inj h2); simp [SimplePoly.prev, hR_len, Nat.mod_eq_of_lt (show m - 1 < m by omega)] at this; omega
      · have := congrArg Fin.val (R.v_inj h2); dsimp only at this; omega
  -- By (O2) at `a`, `dirVec (R.v 0) (R.v k)` lies strictly inside the left sector of R at 0, so `inPoly R mid = leftSideVal R`!
  have hdiag_in : inPoly R ((1 / 2 : ℝ) • R.v ⟨0, by omega⟩ + (1 / 2 : ℝ) • R.v ⟨k, by omega⟩) = leftSideVal R := by
    have hnb_k : R.v ⟨k, by omega⟩ ∈ unitNbs X (C.poly.v ⟨a, ha⟩) :=
      Finset.mem_filter.mpr ⟨hR_mem ⟨k, by omega⟩, by rw [hR_vk]; exact hchord⟩
    have hle := C.nb_in_sector ⟨a, ha⟩ (R.v ⟨k, by omega⟩) hnb_k
    have hnext0 : R.v (R.next ⟨0, by omega⟩) = C.poly.v (C.poly.next ⟨a, ha⟩) := by
      rw [rotatePoly_v]; congr 1; ext
      simp only [SimplePoly.next, hR_len, zero_add, Nat.mod_eq_of_lt (show 1 < m by omega)]
      rw [add_comm]
    have hprev0 : R.v (R.prev ⟨0, by omega⟩) = C.poly.v (C.poly.prev ⟨a, ha⟩) := by
      rw [rotatePoly_v]; congr 1; ext; simp only [SimplePoly.prev, hR_len]
      rw [zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      congr 1; omega
    have hang0 : R.polyAngle ⟨0, by omega⟩ = C.poly.polyAngle ⟨a, ha⟩ := by
      rw [rotatePoly_polyAngle]; congr 1; ext; simp; exact Nat.mod_eq_of_lt ha
    have hne_0k : R.v ⟨0, by omega⟩ ≠ R.v ⟨k, by omega⟩ := fun h => by
      have := congrArg Fin.val (R.v_inj h); dsimp only at this; omega
    have hne_kn : R.v ⟨k, by omega⟩ ≠ R.v (R.next ⟨0, by omega⟩) := fun h => by
      have := congrArg Fin.val (R.v_inj h); simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show 1 < m by omega)] at this; omega
    have hne_kp : R.v ⟨k, by omega⟩ ≠ R.v (R.prev ⟨0, by omega⟩) := fun h => by
      have := congrArg Fin.val (R.v_inj h); simp [SimplePoly.prev, hR_len, Nat.mod_eq_of_lt (show m - 1 < m by omega)] at this; omega
    have hdk : dist (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩) = 1 := by rw [hR_v0, hR_vk]; exact hchord
    have hdn : dist (R.v ⟨0, by omega⟩) (R.v (R.next ⟨0, by omega⟩)) = 1 := hR_edge_d ⟨0, by omega⟩
    have hdp : dist (R.v ⟨0, by omega⟩) (R.v (R.prev ⟨0, by omega⟩)) = 1 := by
      have := hR_edge_d (R.prev ⟨0, by omega⟩); rwa [R.next_prev, dist_comm] at this
    have hdir_kn : dirVec (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩) ≠
        dirVec (R.v ⟨0, by omega⟩) (R.v (R.next ⟨0, by omega⟩)) := by
      intro h; apply hne_kn; rw [dirVec_of_dist_one hdk, dirVec_of_dist_one hdn] at h
      ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
    have hdir_kp : dirVec (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩) ≠
        dirVec (R.v ⟨0, by omega⟩) (R.v (R.prev ⟨0, by omega⟩)) := by
      intro h; apply hne_kp; rw [dirVec_of_dist_one hdk, dirVec_of_dist_one hdp] at h
      ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
    have hpos : 0 < ccwAngle (dirVec (R.v ⟨0, by omega⟩) (R.v (R.next ⟨0, by omega⟩)))
        (dirVec (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩)) :=
      ccwAngle_pos_of_ne (dirVec_unit (R.v_ne_next _)) (dirVec_unit hne_0k) hdir_kn.symm
    have hlt : ccwAngle (dirVec (R.v ⟨0, by omega⟩) (R.v (R.next ⟨0, by omega⟩)))
        (dirVec (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩)) < R.polyAngle ⟨0, by omega⟩ := by
      rw [hR_v0, hnext0, hang0]
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hdir_kp
      rw [hR_v0, hprev0]
      exact unit_eq_of_ccwAngle_eq (dirVec_unit (C.poly.v_ne_next ⟨a, ha⟩))
        (dirVec_unit (by rw [← hR_v0]; exact hne_0k))
        (dirVec_unit (C.poly.v_ne_prev ⟨a, ha⟩)) heq
    obtain ⟨δ, hδ, _, _, hclear⟩ := vertex_clearance R ⟨0, by omega⟩
    set r := min (δ / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
    set z0 := R.v ⟨0, by omega⟩ + r • dirVec (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩)
    have hz0_open : z0 ∈ openSeg (R.v ⟨0, by omega⟩) (R.v ⟨k, by omega⟩) :=
      (add_smul_dirVec_mem_openSeg hr0 (by rw [hdk]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    have hL := inPoly_eq_leftValAt R ⟨0, by omega⟩ hδ hclear (dirVec_unit hne_0k) hr0
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) ⟨hpos, hlt⟩
    rw [leftValAt_eq_leftSideVal] at hL
    rw [← inPoly_eq_mid_of_openSeg hdiag_disj hz0_open, hL]
  -- Split R along [R.v 0, R.v k] via `splitPoly_exists`!
  obtain ⟨Q₁, Q₂, hlen1, hlen2, hQ1_v, _, _, _, _, _, _, hsum_eq⟩ :=
    splitPoly_exists R (by omega) (k := k) (by omega) (by omega) hdiag_disj hdiag_in
  -- By Theorem P1 (`polygon_angle_sum_dichotomy`), `angleSum Q₁ ≥ (k - 1)π` and `angleSum Q₂ ≥ (m - k - 1)π`,
  -- while `angleSum Q₁ + angleSum Q₂ = (m - 2)π`, forcing `angleSum Q₁ = (k - 1)π`!
  have hQ1_ge : ((Q₁.verts.length : ℝ) - 2) * Real.pi ≤ angleSum Q₁ := by
    rcases polygon_angle_sum_dichotomy Q₁ with ⟨_, h⟩ | ⟨_, h⟩
    · exact le_of_eq h.symm
    · rw [h]; linarith [Real.pi_pos]
  have hQ2_ge : ((Q₂.verts.length : ℝ) - 2) * Real.pi ≤ angleSum Q₂ := by
    rcases polygon_angle_sum_dichotomy Q₂ with ⟨_, h⟩ | ⟨_, h⟩
    · exact le_of_eq h.symm
    · rw [h]; linarith [Real.pi_pos]
  have hQ1_sum : angleSum Q₁ = ((k : ℝ) - 1) * Real.pi := by
    have hcast1 : (Q₁.verts.length : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hlen1
    have hcast2 : (Q₂.verts.length : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
      have h1 : Q₂.verts.length + k = m + 1 := by omega
      have h2 : (Q₂.verts.length : ℝ) + (k : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h1
      linarith
    rw [hcast1] at hQ1_ge; rw [hcast2] at hQ2_ge; rw [hR_sum] at hsum_eq
    linarith
  -- Lower bound each vertex angle of `Q₁`:
  -- At `0` and `k`: `≥ π/3`; at internal `1 ≤ r < k`: `Q₁.polyAngle r = C.poly.polyAngle (a + r) ≥ (deg - 1) * (π/3)`!
  have hQ1_edge_d : ∀ i : Fin Q₁.verts.length, dist (Q₁.v i) (Q₁.v (Q₁.next i)) = 1 := by
    intro i
    by_cases hik : i.val = k
    · have hn : Q₁.next i = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hlen1, hik]
      rw [hn, hQ1_v, hQ1_v]; simp only [hik, hR_vk, hR_v0, dist_comm]; exact hchord
    · have hn : Q₁.next i = ⟨i.val + 1, by omega⟩ := by
        ext; simp [SimplePoly.next, hlen1, Nat.mod_eq_of_lt (show i.val + 1 < k + 1 by omega)]
      have hnr : R.next ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        ext; simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
      rw [hn, hQ1_v, hQ1_v]; simpa only [← hnr] using hR_edge_d ⟨i.val, by omega⟩
  have hQ1_ang_end : ∀ i : Fin Q₁.verts.length, Real.pi / 3 ≤ Q₁.polyAngle i := by
    intro i
    have hdn : dist (Q₁.v i) (Q₁.v (Q₁.next i)) = 1 := hQ1_edge_d i
    have hdp : dist (Q₁.v i) (Q₁.v (Q₁.prev i)) = 1 := by
      have := hQ1_edge_d (Q₁.prev i); rwa [Q₁.next_prev, dist_comm] at this
    have hnp_ne : Q₁.v (Q₁.next i) ≠ Q₁.v (Q₁.prev i) := fun h => (Q₁.prev_ne_next i) (Q₁.v_inj h).symm
    have hsep : 1 ≤ dist (Q₁.v (Q₁.next i)) (Q₁.v (Q₁.prev i)) :=
      hX (by rw [hQ1_v]; exact hR_mem _) (by rw [hQ1_v]; exact hR_mem _) hnp_ne
    exact (ccwAngle_unit_nb_bounds hdn hdp hsep).1
  have hQ1_ang_mid : ∀ r : ℕ, 1 ≤ r → (hrk : r < k) →
      (((unitNbs X (C.poly.v ⟨a + r, by omega⟩)).card - 1 : ℕ) : ℝ) * (Real.pi / 3) ≤
        Q₁.polyAngle ⟨r, by omega⟩ := by
    intro r hr1 hrk
    have hn1 : Q₁.next ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
      ext; simp [SimplePoly.next, hlen1, Nat.mod_eq_of_lt (show r + 1 < k + 1 by omega)]
    have hp1 : Q₁.prev ⟨r, by omega⟩ = ⟨r - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev, hlen1]
      rw [show r + (k + 1) - 1 = (r - 1) + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv : Q₁.v ⟨r, by omega⟩ = C.poly.v ⟨a + r, by omega⟩ := by
      rw [hQ1_v, hR_v_lt r (by omega) (by omega)]; congr 1; ext; dsimp only; omega
    have hvn : Q₁.v (Q₁.next ⟨r, by omega⟩) = C.poly.v (C.poly.next ⟨a + r, by omega⟩) := by
      rw [hn1, hQ1_v, hR_v_lt (r + 1) (by omega) (by omega)]
      congr 1; ext; simp only [SimplePoly.next]
      change r + 1 + a = (a + r + 1) % m
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hvp : Q₁.v (Q₁.prev ⟨r, by omega⟩) = C.poly.v (C.poly.prev ⟨a + r, by omega⟩) := by
      rw [hp1, hQ1_v, hR_v_lt (r - 1) (by omega) (by omega)]
      congr 1; ext; simp only [SimplePoly.prev]
      change r - 1 + a = (a + r + m - 1) % m
      rw [show a + r + m - 1 = (a + r - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have heq : Q₁.polyAngle ⟨r, by omega⟩ = C.poly.polyAngle ⟨a + r, by omega⟩ := by
      simp only [SimplePoly.polyAngle, hv, hvn, hvp]
    rw [heq]; exact outer_vertex_angle_ge_deg hX C ⟨a + r, by omega⟩
  -- Sum over `Q₁` and divide by `π / 3`!
  have hsum_lb : (2 + ∑ j ∈ Finset.Ioo a b,
      if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) * (Real.pi / 3) ≤
      angleSum Q₁ := by
    unfold angleSum
    rw [Finset.sum_fin_eq_sum_range]
    have split_range : ∀ (p q : ℕ) (g : ℕ → ℝ), p ≤ q →
        ∑ j ∈ Finset.range q, g j = (∑ j ∈ Finset.range p, g j) + ∑ j ∈ Finset.Ico p q, g j := by
      intro p q g hpq
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le p) hpq]
    rw [split_range k Q₁.verts.length _ (by omega), split_range 1 k _ (by omega)]
    have hIco_k : Finset.Ico k Q₁.verts.length = {k} := by rw [hlen1]; exact Nat.Ico_succ_singleton k
    rw [hIco_k]
    simp only [Finset.sum_range_one, Finset.sum_singleton,
      show 0 < Q₁.verts.length by omega, show k < Q₁.verts.length by omega, dite_true]
    have h0_lb := hQ1_ang_end ⟨0, by omega⟩
    have hk_lb := hQ1_ang_end ⟨k, by omega⟩
    have hmid_lb : (∑ j ∈ Finset.Ioo a b,
        if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) * (Real.pi / 3) ≤
        ∑ r ∈ Finset.Ico 1 k, if h : r < Q₁.verts.length then Q₁.polyAngle ⟨r, h⟩ else 0 := by
      rw [Finset.sum_mul]
      have hrew : (∑ j ∈ Finset.Ioo a b,
          (if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) * (Real.pi / 3)) =
          ∑ r ∈ Finset.Ico 1 k,
            (if h : a + r < m then (((unitNbs X (C.poly.v ⟨a + r, h⟩)).card - 1 : ℕ) : ℝ) * (Real.pi / 3) else 0) := by
        refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
        · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨hja, hjb⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq; rcases Finset.mem_Ioo.mp hj₁ with ⟨h1, _⟩; rcases Finset.mem_Ioo.mp hj₂ with ⟨h2, _⟩; omega
        · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩; exact ⟨a + r, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨hja, hjb⟩
          have hjm : j < m := by omega
          have hjar : a + (j - a) < m := by omega
          rw [dite_eq_left hjm, dite_eq_left hjar]
          have hja_eq : (⟨a + (j - a), hjar⟩ : Fin m) = ⟨j, hjm⟩ := by ext; dsimp only; omega
          rw [hja_eq]
      rw [hrew]
      refine Finset.sum_le_sum fun r hr => ?_
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩
      have har_lt : a + r < m := by omega
      rw [dite_eq_left har_lt, dite_eq_left (show r < Q₁.verts.length by omega)]
      exact hQ1_ang_mid r hr1 hrk
    linarith
  -- Cancel `π / 3 > 0` and rewrite `((deg - 1 : ℕ) : ℝ) = (deg : ℝ) - 1` using `deg ≥ 1` on `C`!
  have hpi3_pos : (0 : ℝ) < Real.pi / 3 := by positivity
  have hsum_real : 2 + ∑ j ∈ Finset.Ioo a b,
      (if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) ≤
      3 * ((k : ℝ) - 1) := by
    have hmul : (2 + ∑ j ∈ Finset.Ioo a b,
        if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) * (Real.pi / 3) ≤
        (3 * ((k : ℝ) - 1)) * (Real.pi / 3) := by
      have hrhs : (3 * ((k : ℝ) - 1)) * (Real.pi / 3) = ((k : ℝ) - 1) * Real.pi := by ring
      rw [hrhs, ← hQ1_sum]; exact hsum_lb
    exact le_of_mul_le_mul_right hmul hpi3_pos
  -- Convert to `ℕ` sum: for every `j ∈ Ioo a b`, `1 ≤ (unitNbs X (C.poly.v ⟨j, _⟩)).card`!
  have hdeg_pos : ∀ j ∈ Finset.Ioo a b, ∀ h : j < m, 1 ≤ (unitNbs X (C.poly.v ⟨j, h⟩)).card := by
    intro j _ hjm
    have hn_mem : C.poly.v (C.poly.next ⟨j, hjm⟩) ∈ unitNbs X (C.poly.v ⟨j, hjm⟩) :=
      Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one _⟩
    exact Finset.one_le_card.mpr ⟨_, hn_mem⟩
  have hsum_nat_eq : ∑ j ∈ Finset.Ioo a b,
      (if h : j < m then (((unitNbs X (C.poly.v ⟨j, h⟩)).card - 1 : ℕ) : ℝ) else 0) =
      (∑ j ∈ Finset.Ioo a b, if h : j < m then ((unitNbs X (C.poly.v ⟨j, h⟩)).card : ℝ) else 0) -
        ((k : ℝ) - 1) := by
    have hcard : ((Finset.Ioo a b).card : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.card_Ioo]
      have h1 : (b - a - 1 : ℕ) + 1 = k := by omega
      have h2 : ((b - a - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
      linarith
    have hones : (∑ _j ∈ Finset.Ioo a b, (1 : ℝ)) = (k : ℝ) - 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [← hones, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_Ioo.mp hj with ⟨hja, hjb⟩
    have hjm : j < m := by omega
    rw [dite_eq_left hjm, dite_eq_left hjm, Nat.cast_sub (hdeg_pos j hj hjm), Nat.cast_one]
  have hnat_real : ((∑ j ∈ Finset.Ioo a b,
      if h : j < m then (unitNbs X (C.poly.v ⟨j, h⟩)).card else 0) + 2 : ℝ) ≤
      (4 * (b - a - 1) : ℕ) := by
    have hcast_sum : ((∑ j ∈ Finset.Ioo a b,
        if h : j < m then (unitNbs X (C.poly.v ⟨j, h⟩)).card else 0 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Ioo a b, if h : j < m then ((unitNbs X (C.poly.v ⟨j, h⟩)).card : ℝ) else 0 := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hcast_rhs : ((4 * (b - a - 1) : ℕ) : ℝ) = 4 * ((k : ℝ) - 1) := by
      have h1 : (b - a - 1 : ℕ) + 1 = k := by omega
      have h2 : ((b - a - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
      push_cast; linarith
    rw [hcast_sum, hcast_rhs]
    rw [hsum_nat_eq] at hsum_real
    linarith
  exact_mod_cast hnat_real

/-- Immediate corollary of `chord_curvature_bound`: if every internal vertex strictly between `a`
and `b` along `C` has degree `≥ 3`, and at most ONE of them has degree `= 3` (all others `≥ 4`),
then `dist (C.poly.v a) (C.poly.v b) ≠ 1` (no unit-distance chord can jump across `(a, b)`!). -/
theorem no_chord_of_at_most_one_deg3 {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) {a b : ℕ} (ha : a < C.poly.verts.length) (hb : b < C.poly.verts.length)
    (hba2 : 2 ≤ b - a) (hba_m : b - a + 2 ≤ C.poly.verts.length)
    (hdeg3 : ∀ j ∈ Finset.Ioo a b, ∀ h : j < C.poly.verts.length, 3 ≤ (unitNbs X (C.poly.v ⟨j, h⟩)).card)
    (hatmost1 : ((Finset.Ioo a b).filter (fun j =>
      if h : j < C.poly.verts.length then (unitNbs X (C.poly.v ⟨j, h⟩)).card = 3 else False)).card ≤ 1) :
    dist (C.poly.v ⟨a, ha⟩) (C.poly.v ⟨b, hb⟩) ≠ 1 := by
  intro hchord
  have hcb := chord_curvature_bound hX C ha hb hba2 hba_m hchord
  set S := Finset.Ioo a b
  set S3 := S.filter (fun j => if h : j < C.poly.verts.length then (unitNbs X (C.poly.v ⟨j, h⟩)).card = 3 else False)
  have hsum_ge : ∑ j ∈ S, (if h : j < C.poly.verts.length then (unitNbs X (C.poly.v ⟨j, h⟩)).card else 0) +
      S3.card ≥ 4 * S.card := by
    have hsplit : ∑ j ∈ S, (if h : j < C.poly.verts.length then (unitNbs X (C.poly.v ⟨j, h⟩)).card else 0) +
        ∑ j ∈ S, (if j ∈ S3 then 1 else 0) ≥ ∑ _j ∈ S, 4 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j < C.poly.verts.length := by rcases Finset.mem_Ioo.mp hj with ⟨_, hjb⟩; omega
      rw [dite_eq_left hjm]
      have hd3 := hdeg3 j hj hjm
      by_cases h3 : (unitNbs X (C.poly.v ⟨j, hjm⟩)).card = 3
      · have hmem : j ∈ S3 := Finset.mem_filter.mpr ⟨hj, by rw [dite_eq_left hjm]; exact h3⟩
        rw [ite_eq_left hmem]; omega
      · have hnot : j ∉ S3 := fun h => h3 (by have := (Finset.mem_filter.mp h).2; rwa [dite_eq_left hjm] at this)
        rw [ite_eq_right hnot]; omega
    have hcard3 : ∑ j ∈ S, (if j ∈ S3 then 1 else 0) = S3.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext j; simp only [Finset.mem_filter, S3]; tauto
    rw [hcard3, Finset.sum_const, smul_eq_mul, mul_comm] at hsplit
    exact hsplit
  have hScard : S.card = b - a - 1 := Nat.card_Ioo a b
  omega

/-- Immediate corollary of `chord_curvature_bound` for ANY chord of span `2` (`b = a + 2`):
if the single vertex `a + 1` between `a` and `a + 2` has degree `≥ 3`, no chord connects `a` and `a + 2`. -/
theorem no_chord_span2_of_deg_ge3 {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) {a : ℕ} (ha : a + 2 < C.poly.verts.length)
    (hm4 : 4 ≤ C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v ⟨a + 1, by omega⟩)).card) :
    dist (C.poly.v ⟨a, by omega⟩) (C.poly.v ⟨a + 2, ha⟩) ≠ 1 := by
  intro hchord
  have hcb := chord_curvature_bound hX C (a := a) (b := a + 2) (by omega) ha (by omega) (by omega) hchord
  have hIoo : Finset.Ioo a (a + 2) = {a + 1} := by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
  rw [hIoo, Finset.sum_singleton, dite_eq_left (show a + 1 < C.poly.verts.length by omega)] at hcb
  omega

end Erdos1066.Lower5_19.OuterFace
