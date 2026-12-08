import Conjectures.Erdos.P1066.Lower519PolygonalJordan
import Conjectures.Erdos.P1066.Lower519PolygonAngleSumP1


section

/-!
# Simple Polygon Angle-Sum Dichotomy, `argmin` Outer-Face Walk, and Chord Curvature Split

Builds on `Erdos1066.Lower5_19_PolygonalJordan` (zero `sorri`, zero `hostDecide`, standard axyms):

1. **`chainXor` / `edgesXor` list-algebra formulation of `inPoly`:**
   Eliminates dependent `Fin` index arithmetic when proving rotation, reversal, collinear-vertex
   deletion, and diagonal-split XOR cancellation (`inPoly P x = xor (inPoly P₁ x) (inPoly P₂ x)`).
2. **Polygon Operations (`rotatePoly`, `reversePoly`, `remove_collinear_zero`, `splitPoly`).**
3. **Simple Polygon Angle-Sum Dichotomy (`polygon_angle_sum_of_leftSideVal_true`,
   `polygon_angle_sum_dichotomy`):**
   Strong induction on `m ≥ 3` via collinear removal + barycentric single-diagonal splitting!
4. **RotationSystemss `argmin` Outer-Face Walk (`outer_cycle_exists`, `(O1)`, `(O2)`, `(O3)`)** and
   **Zero-Subgraph Chord Curvature Bound (`chord_curvature_bound`)**.
-/

namespace Erdos1066.Lower5_19.PolygonalJordan

open SimplePoly

set_option maxHeartbeats 400000 in
/-- **Inductive Step (Barycentric Single-Diagonal Cut):** Every `SimplePoly` with `m ≥ 4` and
`leftSideVal P = true` admits a rotation `Q` and an interior diagonal splitting `Q` into two
strictly smaller CCW-oriented simple polygons `P₁, P₂` with `|P₁| + |P₂| = m + 2` and
`angleSum P = angleSum P₁ + angleSum P₂`. -/
lemma exists_ccw_diagonal_split (P : SimplePoly) (hm4 : 4 ≤ P.verts.length)
    (hL : leftSideVal P = true) :
    ∃ (P₁ P₂ : SimplePoly),
      P₁.verts.length < P.verts.length ∧
      P₂.verts.length < P.verts.length ∧
      P₁.verts.length + P₂.verts.length = P.verts.length + 2 ∧
      leftSideVal P₁ = true ∧
      leftSideVal P₂ = true ∧
      angleSum P = angleSum P₁ + angleSum P₂ := by
  -- Step 1: Rotate lex-min vertex to index 0
  obtain ⟨ilexm, hlexm⟩ := exists_lexMin P
  set R := rotatePoly P ilexm.val
  have hR_len : R.verts.length = P.verts.length := List.length_rotate P.verts ilexm.val
  have hR_L : leftSideVal R = true := by rw [rotatePoly_leftSideVal, hL]
  have hR_sum : angleSum R = angleSum P := rotatePoly_angleSum P ilexm.val
  have hR_lex : ∀ j : Fin R.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (R.v ⟨0, by omega⟩) (R.v j) := by
    intro j hj
    have hv0 : R.v ⟨0, by omega⟩ = P.v ilexm := by
      rw [rotatePoly_v]; congr 1; ext; simp [Nat.mod_eq_of_lt ilexm.isLt]
    rw [hv0, rotatePoly_v]
    apply hlexm
    intro heq
    apply hj; ext
    have hval := congrArg Fin.val heq; dsimp only at hval
    have hj_lt : j.val < P.verts.length := by omega
    have hil_lt : ilexm.val < P.verts.length := ilexm.isLt
    dsimp only
    by_cases hsum : j.val + ilexm.val < P.verts.length
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [show j.val + ilexm.val = (j.val + ilexm.val - P.verts.length) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  set i0 : Fin R.verts.length := ⟨0, by omega⟩
  set i1 : Fin R.verts.length := ⟨1, by omega⟩
  set im : Fin R.verts.length := ⟨R.verts.length - 1, by omega⟩
  have hn0 : R.next i0 = i1 := by
    ext; simp [SimplePoly.next, i0, i1, Nat.mod_eq_of_lt (show 1 < R.verts.length by omega)]
  have hp0 : R.prev i0 = im := by
    ext; simp [SimplePoly.prev, i0, im, Nat.mod_eq_of_lt (show R.verts.length - 1 < R.verts.length by omega)]
  have hnm : R.next im = i0 := by
    ext; simp [SimplePoly.next, im, i0, show R.verts.length - 1 + 1 = R.verts.length by omega]
  have hR_ang0_lt_pi : R.polyAngle i0 < Real.pi :=
    (lexMin_angle_ne_pi_and_leftSideVal R hR_lex).2.mp hR_L
  -- Step 2: Barycentric coordinates relative to Δ = (a, b, c) = (R.v 0, R.v 1, R.v (m-1))
  set a := R.v i0
  set b := R.v i1
  set c := R.v im
  have hab_ne : a ≠ b := by change R.v i0 ≠ R.v i1; rw [← hn0]; exact R.v_ne_next i0
  have hac_ne : a ≠ c := by change R.v i0 ≠ R.v im; rw [← hp0]; exact R.v_ne_prev i0
  set e1 := b - a
  set e2 := c - a
  set D := cross2 e1 e2
  have hD_pos : 0 < D := by
    have hdir_pos : 0 < cross2 (dirVec a b) (dirVec a c) := by
      have h1 := (ccwAngle_lt_pi_iff (dirVec_unit (R.v_ne_next i0)) (dirVec_unit (R.v_ne_prev i0))).mp
        ⟨(R.polyAngle_mem_Ioo i0).1, hR_ang0_lt_pi⟩
      simpa only [a, b, c, hn0, hp0] using h1
    have hd1 : 0 < dist a b := dist_pos.mpr hab_ne
    have hd2 : 0 < dist a c := dist_pos.mpr hac_ne
    have hsc : cross2 (dirVec a b) (dirVec a c) = (1 / dist a b) * (1 / dist a c) * D := by
      simp only [D, e1, e2, dirVec, cross2_smul_left, cross2_smul_right]; ring
    rw [hsc] at hdir_pos
    have hprod_pos : 0 < (1 / dist a b) * (1 / dist a c) := by positivity
    nlinarith
  let sb : Plane → ℝ := fun p => cross2 (p - a) e2 / D
  let tb : Plane → ℝ := fun p => cross2 e1 (p - a) / D
  let fb : Plane → ℝ := fun p => sb p + tb p
  have hrecon : ∀ p : Plane, p = (1 - sb p - tb p) • a + sb p • b + tb p • c := by
    intro p
    have hD0 : D ≠ 0 := ne_of_gt hD_pos
    ext coord; fin_cases coord
    · change p 0 = (1 - sb p - tb p) * a 0 + sb p * b 0 + tb p * c 0
      simp only [sb, tb]; field_simp [hD0]
      simp only [D, e1, e2, cross2, PiLp.sub_apply]; ring
    · change p 1 = (1 - sb p - tb p) * a 1 + sb p * b 1 + tb p * c 1
      simp only [sb, tb]; field_simp [hD0]
      simp only [D, e1, e2, cross2, PiLp.sub_apply]; ring
  have hsb_aff : ∀ (p q : Plane) (r : ℝ), sb ((1 - r) • p + r • q) = (1 - r) * sb p + r * sb q := by
    intro p q r; simp only [sb, cross2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hD0 : D ≠ 0 := ne_of_gt hD_pos; field_simp [hD0]; ring
  have htb_aff : ∀ (p q : Plane) (r : ℝ), tb ((1 - r) • p + r • q) = (1 - r) * tb p + r * tb q := by
    intro p q r; simp only [tb, cross2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hD0 : D ≠ 0 := ne_of_gt hD_pos; field_simp [hD0]; ring
  have hfb_aff : ∀ (p q : Plane) (r : ℝ), fb ((1 - r) • p + r • q) = (1 - r) * fb p + r * fb q := by
    intro p q r; simp only [fb, hsb_aff, htb_aff]; ring
  have hsb_a : sb a = 0 := by simp [sb, cross2]
  have htb_a : tb a = 0 := by simp [tb, cross2]
  have hsb_b : sb b = 1 := by simp [sb, D, e1, div_self (ne_of_gt hD_pos)]
  have htb_b : tb b = 0 := by simp [tb, e1, cross2_self]
  have hsb_c : sb c = 0 := by simp [sb, e2, cross2_self]
  have htb_c : tb c = 1 := by simp [tb, D, e2, div_self (ne_of_gt hD_pos)]
  have hmem_ab : ∀ z : Plane, 0 ≤ sb z → sb z ≤ 1 → tb z = 0 → z ∈ closedSeg a b := by
    intro z hs0 hs1 ht0
    refine ⟨sb z, hs0, hs1, ?_⟩
    have := hrecon z; rw [ht0] at this; simpa using this
  have hmem_ac : ∀ z : Plane, 0 ≤ tb z → tb z ≤ 1 → sb z = 0 → z ∈ closedSeg c a := by
    intro z ht0 ht1 hs0
    rw [closedSeg_symm]
    refine ⟨tb z, ht0, ht1, ?_⟩
    have := hrecon z; rw [hs0] at this; simpa using this
  -- Helper: NO edge `e_j` (`1 ≤ j ≤ m - 2`) can contain a point with `s ≥ 0, t ≥ 0, s + t < 1, (s = 0 ∨ t = 0)`!
  have hno_hit_legs : ∀ (j : Fin R.verts.length), 1 ≤ j.val → j.val + 1 < R.verts.length →
      ∀ y ∈ closedSeg (R.v j) (R.v (R.next j)),
        0 ≤ sb y → 0 ≤ tb y → fb y < 1 → sb y = 0 ∨ tb y = 0 → False := by
    intro j hj1 hjl y hy hsy hty hfy hzero
    have hj_ne_0 : j ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
    have hj_ne_m : j ≠ im := fun h => by have := congrArg Fin.val h; simp [im] at this; omega
    have hnj_ne_0 : R.next j ≠ i0 := by
      intro h; have := congrArg Fin.val h
      simp [SimplePoly.next, i0, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
    rcases hzero with hs0 | ht0
    · have hy_ac : y ∈ closedSeg (R.v im) (R.v (R.next im)) := by
        rw [hnm]; exact hmem_ac y hty (by unfold fb at hfy; linarith) hs0
      have hbase := R.edges_disjoint_v hj_ne_m
      by_cases hnj : R.next j = im
      · have hinter := hbase.2 hnj
        have : y ∈ closedSeg (R.v j) (R.v (R.next j)) ∩ closedSeg (R.v im) (R.v (R.next im)) := ⟨hy, hy_ac⟩
        rw [hinter, Set.mem_singleton_iff] at this
        rw [this] at hfy; change sb c + tb c < 1 at hfy; rw [hsb_c, htb_c] at hfy; linarith
      · exact Set.disjoint_left.mp (hbase.1 ⟨hnj, by rw [hnm]; exact hj_ne_0.symm⟩) hy hy_ac
    · have hy_ab : y ∈ closedSeg (R.v i0) (R.v (R.next i0)) := by
        rw [hn0]; exact hmem_ab y hsy (by unfold fb at hfy; linarith) ht0
      have hbase := R.edges_disjoint_v hj_ne_0
      by_cases hj1' : j = i1
      · have hbase' := R.edges_disjoint_v hj_ne_0.symm
        have hinter := hbase'.2 (by rw [hn0, hj1'])
        have : y ∈ closedSeg (R.v i0) (R.v (R.next i0)) ∩ closedSeg (R.v j) (R.v (R.next j)) := ⟨hy_ab, hy⟩
        rw [hinter, Set.mem_singleton_iff] at this
        rw [this, hj1'] at hfy; change sb b + tb b < 1 at hfy; rw [hsb_b, htb_b] at hfy; linarith
      · exact Set.disjoint_left.mp (hbase.1 ⟨hnj_ne_0, by rw [hn0]; exact fun h => hj1' h.symm⟩) hy hy_ab
  -- Set S of non-adjacent vertices `2 ≤ j ≤ m - 2` inside closed triangle Δ
  let S : Finset (Fin R.verts.length) := Finset.univ.filter fun j =>
    2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length ∧ 0 ≤ sb (R.v j) ∧ 0 ≤ tb (R.v j) ∧ fb (R.v j) ≤ 1
  -- Every vertex `j ∈ S` has strictly positive `sb > 0` and `tb > 0`!
  have hS_pos : ∀ j ∈ S, 0 < sb (R.v j) ∧ 0 < tb (R.v j) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hj2, hjm, hsb0, htb0, hfb1⟩
    constructor
    · refine lt_of_le_of_ne hsb0 ?_
      intro hs0
      have hmem : R.v j ∈ closedSeg (R.v im) (R.v (R.next im)) := by
        rw [hnm]; exact hmem_ac (R.v j) htb0 (by unfold fb at hfb1; linarith) hs0.symm
      rcases (R.v_mem_edge_iff j im).mp hmem with h | h
      · have := congrArg Fin.val h; simp [im] at this; omega
      · rw [hnm] at h; have := congrArg Fin.val h; simp [i0] at this; omega
    · refine lt_of_le_of_ne htb0 ?_
      intro ht0
      have hmem : R.v j ∈ closedSeg (R.v i0) (R.v (R.next i0)) := by
        rw [hn0]; exact hmem_ab (R.v j) hsb0 (by unfold fb at hfb1; linarith) ht0.symm
      rcases (R.v_mem_edge_iff j i0).mp hmem with h | h
      · have := congrArg Fin.val h; simp [i0] at this; omega
      · rw [hn0] at h; have := congrArg Fin.val h; simp [i1] at this; omega
  -- Shared walk-to-legs contradiction helper (eliminates duplicate code across B1 & B2!):
  have hwalk_to_legs : ∀ (j : Fin R.verts.length), 1 ≤ j.val → j.val + 1 < R.verts.length →
      ∀ (z u : Plane), 0 < sb z → 0 < tb z → fb z ≤ 1 →
      fb u < 1 → (sb u < 0 ∨ tb u < 0) →
      closedSeg z u ⊆ closedSeg (R.v j) (R.v (R.next j)) → False := by
    intro j hj1 hjl z u hsz htz hfz hfu hout hseg_sub
    let lamS : ℝ := if sb u < 0 then sb z / (sb z - sb u) else 2
    let lamT : ℝ := if tb u < 0 then tb z / (tb z - tb u) else 2
    let lam : ℝ := min lamS lamT
    have hlam_pos : 0 < lam := by
      apply lt_min
      · dsimp only [lamS]; split_ifs with hs
        · exact div_pos hsz (by linarith)
        · norm_num
      · dsimp only [lamT]; split_ifs with ht
        · exact div_pos htz (by linarith)
        · norm_num
    have hlam_lt1 : lam < 1 := by
      rcases hout with hs | ht
      · exact lt_of_le_of_lt (min_le_left _ _) (by dsimp only [lamS]; rw [ite_eq_left hs, div_lt_one (by linarith)]; linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by dsimp only [lamT]; rw [ite_eq_left ht, div_lt_one (by linarith)]; linarith)
    let y : Plane := (1 - lam) • z + lam • u
    have hy_ej : y ∈ closedSeg (R.v j) (R.v (R.next j)) :=
      hseg_sub ⟨lam, le_of_lt hlam_pos, le_of_lt hlam_lt1, rfl⟩
    have hsy_nn : 0 ≤ sb y := by
      dsimp only [y]; rw [hsb_aff]
      by_cases hs : sb u < 0
      · have hle : lam ≤ sb z / (sb z - sb u) := by
          calc lam ≤ lamS := min_le_left _ _
            _ = sb z / (sb z - sb u) := by simp only [lamS, ite_eq_left hs]
        have hmul : lam * (sb z - sb u) ≤ sb z := (le_div_iff₀ (by linarith)).mp hle
        linarith
      · push Not at hs; exact convex_comb_nonneg (le_of_lt hsz) hs (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
    have hty_nn : 0 ≤ tb y := by
      dsimp only [y]; rw [htb_aff]
      by_cases ht : tb u < 0
      · have hle : lam ≤ tb z / (tb z - tb u) := by
          calc lam ≤ lamT := min_le_right _ _
            _ = tb z / (tb z - tb u) := by simp only [lamT, ite_eq_left ht]
        have hmul : lam * (tb z - tb u) ≤ tb z := (le_div_iff₀ (by linarith)).mp hle
        linarith
      · push Not at ht; exact convex_comb_nonneg (le_of_lt htz) ht (le_of_lt hlam_pos) (le_of_lt hlam_lt1)
    have hfy_lt1 : fb y < 1 := by
      dsimp only [y]; rw [hfb_aff]
      exact convex_comb_lt_of_le_lt hfz hfu hlam_pos (le_of_lt hlam_lt1)
    have hy_zero : sb y = 0 ∨ tb y = 0 := by
      rcases min_cases lamS lamT with ⟨hlam_eq, _⟩ | ⟨hlam_eq, _⟩
      · left; dsimp only [y]; rw [hsb_aff]
        have hle' : lam = lamS := hlam_eq
        have hs : sb u < 0 := by
          by_contra h; dsimp only [lamS] at hle'; rw [ite_eq_right h] at hle'; linarith
        rw [hle']; dsimp only [lamS]; rw [ite_eq_left hs]
        field_simp [show sb z - sb u ≠ 0 by linarith]; ring
      · right; dsimp only [y]; rw [htb_aff]
        have hle' : lam = lamT := hlam_eq
        have ht : tb u < 0 := by
          by_contra h; dsimp only [lamT] at hle'; rw [ite_eq_right h] at hle'; linarith
        rw [hle']; dsimp only [lamT]; rw [ite_eq_left ht]
        field_simp [show tb z - tb u ≠ 0 by linarith]; ring
    exact hno_hit_legs j hj1 hjl y hy_ej hsy_nn hty_nn hfy_lt1 hy_zero
  -- Unified open sub-triangle lemma: for ANY `c* ∈ (0, 1]` with `∀ j ∈ S, c* ≤ fb (R.v j)`,
  -- `T(c*) = { z | 0 < sb z ∧ 0 < tb z ∧ fb z < c* }` is disjoint from `R.boundary`
  -- AND satisfies `∀ z ∈ T(c*), inPoly R z = true`!
  have hopenTri : ∀ (cstar : ℝ), 0 < cstar → cstar ≤ 1 → (∀ j ∈ S, cstar ≤ fb (R.v j)) →
      (∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → z ∉ R.boundary) ∧
      (∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → inPoly R z = true) := by
    intro cstar hc0 hc1 hcmin
    have hdisj_T : ∀ z : Plane, 0 < sb z → 0 < tb z → fb z < cstar → z ∉ R.boundary := by
      intro z hsz htz hfz hbd
      obtain ⟨j, hz_ej⟩ := Set.mem_iUnion.mp hbd
      have hj_ne_0 : j ≠ i0 := by
        intro hj0; subst hj0; rw [hn0] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [htb_aff, htb_a, htb_b] at htz; linarith
      have hj_ne_m : j ≠ im := by
        intro hjm; subst hjm; rw [hnm] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [hsb_aff, hsb_c, hsb_a] at hsz; linarith
      have hj1 : 1 ≤ j.val := by
        by_contra h; push Not at h; exact hj_ne_0 (Fin.ext (by simp [i0]; omega))
      have hjl : j.val + 1 < R.verts.length := by
        by_contra h; push Not at h; exact hj_ne_m (Fin.ext (by simp [im]; omega))
      rcases hz_ej with ⟨r, hr0, hr1, hr_eq⟩
      have hfz_eq : fb z = (1 - r) * fb (R.v j) + r * fb (R.v (R.next j)) := by
        rw [hr_eq, hfb_aff]
      have hex_u : ∃ (ju : Fin R.verts.length), fb (R.v ju) < cstar ∧
          closedSeg z (R.v ju) ⊆ closedSeg (R.v j) (R.v (R.next j)) := by
        by_cases h1 : fb (R.v j) < cstar
        · refine ⟨j, h1, ?_⟩
          intro y ⟨lam, hlam0, hlam1, hy⟩
          have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
          refine ⟨(1 - lam) * r, hb.1, hb.2.1, ?_⟩
          rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · push Not at h1
          have h2 : fb (R.v (R.next j)) < cstar := convex_comb_snd_lt hr0 hr1 (by linarith) h1
          refine ⟨R.next j, h2, ?_⟩
          intro y ⟨lam, hlam0, hlam1, hy⟩
          have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
          refine ⟨(1 - lam) * r + lam, hb.2.2.1, hb.2.2.2, ?_⟩
          rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨ju, hfu_lt, hseg_sub⟩ := hex_u
      have hju_ne_0 : ju ≠ i0 := by
        intro h0
        have hmem_ju : R.v ju ∈ closedSeg (R.v j) (R.v (R.next j)) := hseg_sub (right_mem_closedSeg _ _)
        rcases (R.v_mem_edge_iff ju j).mp hmem_ju with h | h
        · rw [h0] at h; exact hj_ne_0 h.symm
        · rw [h0] at h; have := congrArg Fin.val h
          simp [i0, SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
      have hju_ne_1 : ju ≠ i1 := by
        intro h1; rw [h1] at hfu_lt; change sb b + tb b < cstar at hfu_lt; rw [hsb_b, htb_b] at hfu_lt; linarith
      have hju_ne_m : ju ≠ im := by
        intro hm'; rw [hm'] at hfu_lt; change sb c + tb c < cstar at hfu_lt; rw [hsb_c, htb_c] at hfu_lt; linarith
      have hju_range : 2 ≤ ju.val ∧ ju.val + 2 ≤ R.verts.length := by
        have h0 : ju.val ≠ 0 := fun h => hju_ne_0 (Fin.ext h)
        have h1 : ju.val ≠ 1 := fun h => hju_ne_1 (Fin.ext h)
        have hm' : ju.val ≠ R.verts.length - 1 := fun h => hju_ne_m (Fin.ext h)
        omega
      have hju_out : sb (R.v ju) < 0 ∨ tb (R.v ju) < 0 := by
        by_contra h; push Not at h
        have hmemS : ju ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hju_range.1, hju_range.2, h.1, h.2, le_of_lt (lt_of_lt_of_le hfu_lt hc1)⟩
        linarith [hcmin ju hmemS]
      exact hwalk_to_legs j hj1 hjl z (R.v ju) hsz htz (le_of_lt (lt_of_lt_of_le hfz hc1))
        (lt_of_lt_of_le hfu_lt hc1) hju_out hseg_sub
    refine ⟨hdisj_T, ?_⟩
    obtain ⟨δ, hδ, _, _, hclear⟩ := vertex_clearance R i0
    set m_mid := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c
    have hm_aff : m_mid = (1 - (1 / 2 : ℝ)) • b + (1 / 2 : ℝ) • c := by
      ext coord; simp only [m_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hm_ne : a ≠ m_mid := by
      intro h
      have hsb_m : sb m_mid = 1 / 2 := by rw [hm_aff, hsb_aff, hsb_b, hsb_c]; ring
      rw [← h, hsb_a] at hsb_m; norm_num at hsb_m
    set um := dirVec a m_mid
    have hum_u : um 0 ^ 2 + um 1 ^ 2 = 1 := dirVec_unit hm_ne
    have hdm : 0 < dist a m_mid := dist_pos.mpr hm_ne
    have hum_left : 0 < ccwAngle (dirVec a b) um ∧ ccwAngle (dirVec a b) um < R.polyAngle i0 := by
      have hd1 : 0 < dist a b := dist_pos.mpr hab_ne
      have hd2 : 0 < dist a c := dist_pos.mpr hac_ne
      have hm_sub : m_mid - a = (1 / 2 : ℝ) • e1 + (1 / 2 : ℝ) • e2 := by
        ext coord; simp only [m_mid, e1, e2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc12 : 0 < cross2 (dirVec a b) (dirVec a c) := by
        have h1 : cross2 (dirVec a b) (dirVec a c) = (1 / dist a b) * (1 / dist a c) * D := by
          simp only [D, e1, e2, dirVec, cross2_smul_left, cross2_smul_right]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hd1) (one_div_pos.mpr hd2)) hD_pos
      have hc1m : 0 < cross2 (dirVec a b) um := by
        have h1 : cross2 (dirVec a b) um = (1 / dist a b) * (1 / dist a m_mid) * ((1 / 2) * D) := by
          have : cross2 e1 (m_mid - a) = (1 / 2) * D := by
            rw [hm_sub, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self]; simp [D]
          simp only [um, dirVec, cross2_smul_left, cross2_smul_right]; change _ * (_ * cross2 e1 (m_mid - a)) = _
          rw [this]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hd1) (one_div_pos.mpr hdm)) (mul_pos (by norm_num) hD_pos)
      have hcm2 : 0 < cross2 um (dirVec a c) := by
        have h1 : cross2 um (dirVec a c) = (1 / dist a m_mid) * (1 / dist a c) * ((1 / 2) * D) := by
          have : cross2 (m_mid - a) e2 = (1 / 2) * D := by
            rw [hm_sub, cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self]; simp [D]
          simp only [um, dirVec, cross2_smul_left, cross2_smul_right]; change _ * (_ * cross2 (m_mid - a) e2) = _
          rw [this]; ring
        rw [h1]; exact mul_pos (mul_pos (one_div_pos.mpr hdm) (one_div_pos.mpr hd2)) (mul_pos (by norm_num) hD_pos)
      have hlt := ccwAngle_lt_of_cross2_pos (dirVec_unit hab_ne) (dirVec_unit hac_ne) hum_u hc12 hc1m hcm2
      simpa only [SimplePoly.polyAngle, a, b, c, hn0, hp0] using hlt
    set r0 := min (δ / 2) (cstar * dist a m_mid / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hδ) (half_pos (mul_pos hc0 hdm))
    set z0 := a + r0 • um
    have hz0_in : inPoly R z0 = true := by
      have h1 := inPoly_eq_leftValAt R i0 hδ hclear hum_u hr0_pos
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by simpa only [a, b, hn0] using hum_left)
      rw [leftValAt_eq_leftSideVal, hR_L] at h1; exact h1
    have hz0_s : sb z0 = r0 / (2 * dist a m_mid) := by
      have hz0_eq : z0 = (1 - r0 / dist a m_mid) • a + (r0 / dist a m_mid) • m_mid := by
        ext coord; simp only [z0, um, dirVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hdm]; ring
      rw [hz0_eq, hsb_aff, hsb_a, hm_aff, hsb_aff, hsb_b, hsb_c]; field_simp [ne_of_gt hdm]; ring
    have hz0_t : tb z0 = r0 / (2 * dist a m_mid) := by
      have hz0_eq : z0 = (1 - r0 / dist a m_mid) • a + (r0 / dist a m_mid) • m_mid := by
        ext coord; simp only [z0, um, dirVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hdm]; ring
      rw [hz0_eq, htb_aff, htb_a, hm_aff, htb_aff, htb_b, htb_c]; field_simp [ne_of_gt hdm]; ring
    have hz0_s_pos : 0 < sb z0 := by rw [hz0_s]; exact div_pos hr0_pos (mul_pos two_pos hdm)
    have hz0_t_pos : 0 < tb z0 := by rw [hz0_t]; exact div_pos hr0_pos (mul_pos two_pos hdm)
    have hz0_f_lt : fb z0 < cstar := by
      change sb z0 + tb z0 < cstar
      rw [hz0_s, hz0_t]
      have hr0_le : r0 ≤ cstar * dist a m_mid / 2 := min_le_right _ _
      have : r0 / (2 * dist a m_mid) + r0 / (2 * dist a m_mid) = r0 / dist a m_mid := by ring
      rw [this, div_lt_iff₀ hdm]; linarith
    intro z hsz htz hfz
    rw [← hz0_in]
    apply inPoly_segment_inv R
    rw [Set.disjoint_left]
    intro y ⟨lam, hlam0, hlam1, hy⟩
    rw [hy]
    apply hdisj_T
    · rw [hsb_aff]; exact convex_comb_pos hsz hz0_s_pos hlam0 hlam1
    · rw [htb_aff]; exact convex_comb_pos htz hz0_t_pos hlam0 hlam1
    · rw [hfb_aff]; exact convex_comb_lt hfz hz0_f_lt hlam0 hlam1
  -- Step 3: Case split on whether S is nonempty (Subcase B2) or empty (Subcase B1)!
  by_cases hSne : S.Nonempty
  · -- Subcase B2: pick k ∈ S minimizing fb (R.v k)
    obtain ⟨jk, hjk_mem, hjk_min⟩ := Finset.exists_min_image S (fun j => fb (R.v j)) hSne
    have hjk_f := Finset.mem_filter.mp hjk_mem
    have hjk_pos := hS_pos jk hjk_mem
    have hfk_pos : 0 < fb (R.v jk) := by unfold fb; linarith [hjk_pos.1, hjk_pos.2]
    have hT := hopenTri (fb (R.v jk)) hfk_pos hjk_f.2.2.2.2.2 hjk_min
    have hdiag_disj : Disjoint (openSeg (R.v i0) (R.v jk)) R.boundary := by
      rw [Set.disjoint_left]
      rintro z ⟨r, hr0, hr1, rfl⟩
      apply hT.1
      · rw [hsb_aff, hsb_a]; linarith [mul_pos hr0 hjk_pos.1]
      · rw [htb_aff, htb_a]; linarith [mul_pos hr0 hjk_pos.2]
      · rw [hfb_aff]; change (1 - r) * (sb a + tb a) + r * fb (R.v jk) < fb (R.v jk)
        rw [hsb_a, htb_a]
        have := mul_lt_mul_of_pos_right hr1 hfk_pos; linarith
    have hdiag_in : inPoly R ((1 / 2 : ℝ) • R.v i0 + (1 / 2 : ℝ) • R.v jk) = leftSideVal R := by
      rw [hR_L]
      have hmid_eq : (1 / 2 : ℝ) • R.v i0 + (1 / 2 : ℝ) • R.v jk = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • R.v jk := by
        ext coord; simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmid_eq]
      apply hT.2
      · rw [hsb_aff, hsb_a]; linarith [hjk_pos.1]
      · rw [htb_aff, htb_a]; linarith [hjk_pos.2]
      · rw [hfb_aff]; change (1 - 1 / 2) * (sb a + tb a) + 1 / 2 * fb (R.v jk) < fb (R.v jk)
        rw [hsb_a, htb_a]; linarith
    obtain ⟨P₁, P₂, hlen1, hlen2, hP1_v, _, _, _, hP1_ang0, _, hleft_eq, hsum_eq⟩ :=
      splitPoly_exists R (by omega) (k := jk.val) hjk_f.2.1 hjk_f.2.2.1 hdiag_disj hdiag_in
    have hP1_lex : ∀ j : Fin P₁.verts.length, j ≠ ⟨0, by omega⟩ → lexLt (P₁.v ⟨0, by omega⟩) (P₁.v j) := by
      intro j hj
      rw [hP1_v ⟨0, by omega⟩, hP1_v j]
      apply hR_lex; intro heq; apply hj; ext
      have := congrArg Fin.val heq; exact this
    have hP1_L : leftSideVal P₁ = true :=
      (lexMin_angle_ne_pi_and_leftSideVal P₁ hP1_lex).2.mpr (lt_trans hP1_ang0 hR_ang0_lt_pi)
    have hP2_L : leftSideVal P₂ = true := (hleft_eq hR_L).symm.trans hP1_L
    exact ⟨P₁, P₂, by omega, by omega, by omega, hP1_L, hP2_L, by rw [← hR_sum, hsum_eq]⟩
  · -- Subcase B1: S = ∅! Cut ear diagonal [b, c] = [R.v 1, R.v (m-1)]!
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hT := hopenTri 1 zero_lt_one (le_refl 1) (by intro j hj; rw [hSne] at hj; simp at hj)
    have hbc_disj : Disjoint (openSeg b c) R.boundary := by
      rw [Set.disjoint_left]
      intro z ⟨rz, hrz0, hrz1, hrz_eq⟩ hbd
      have hsz : sb z = 1 - rz := by rw [hrz_eq, hsb_aff, hsb_b, hsb_c]; ring
      have htz : tb z = rz := by rw [hrz_eq, htb_aff, htb_b, htb_c]; ring
      have hfz : fb z = 1 := by change sb z + tb z = 1; linarith
      obtain ⟨j, hz_ej⟩ := Set.mem_iUnion.mp hbd
      have hj_ne_0 : j ≠ i0 := by
        intro hj0; subst hj0; rw [hn0] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [htb_aff, htb_a, htb_b] at htz; linarith
      have hj_ne_m : j ≠ im := by
        intro hjm; subst hjm; rw [hnm] at hz_ej
        rcases hz_ej with ⟨r, _, _, rfl⟩
        rw [hsb_aff, hsb_c, hsb_a] at hsz; linarith
      have hj1 : 1 ≤ j.val := by
        by_contra h; push Not at h; exact hj_ne_0 (Fin.ext (by simp [i0]; omega))
      have hjl : j.val + 1 < R.verts.length := by
        by_contra h; push Not at h; exact hj_ne_m (Fin.ext (by simp [im]; omega))
      rcases hz_ej with ⟨r, hr0, hr1, hr_eq⟩
      have hfz_comb : (1 - r) * fb (R.v j) + r * fb (R.v (R.next j)) = 1 := by
        rw [← hfb_aff, ← hr_eq, hfz]
      by_cases hlt1 : fb (R.v j) < 1 ∨ fb (R.v (R.next j)) < 1
      · have hex_u : ∃ (ju : Fin R.verts.length), fb (R.v ju) < 1 ∧
            closedSeg z (R.v ju) ⊆ closedSeg (R.v j) (R.v (R.next j)) := by
          rcases hlt1 with h1 | h2
          · refine ⟨j, h1, ?_⟩
            intro y ⟨lam, hlam0, hlam1, hy⟩
            have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
            refine ⟨(1 - lam) * r, hb.1, hb.2.1, ?_⟩
            rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · refine ⟨R.next j, h2, ?_⟩
            intro y ⟨lam, hlam0, hlam1, hy⟩
            have hb := convex_comb_subseg_bounds hr0 hr1 hlam0 hlam1
            refine ⟨(1 - lam) * r + lam, hb.2.2.1, hb.2.2.2, ?_⟩
            rw [hy, hr_eq]; ext coord; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨ju, hfu_lt, hseg_sub⟩ := hex_u
        have hju_ne_0 : ju ≠ i0 := by
          intro h0
          have hmem_ju : R.v ju ∈ closedSeg (R.v j) (R.v (R.next j)) := hseg_sub (right_mem_closedSeg _ _)
          rcases (R.v_mem_edge_iff ju j).mp hmem_ju with h | h
          · rw [h0] at h; exact hj_ne_0 h.symm
          · rw [h0] at h; have := congrArg Fin.val h
            simp [i0, SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)] at this
        have hju_ne_1 : ju ≠ i1 := by
          intro h1; rw [h1] at hfu_lt; change sb b + tb b < 1 at hfu_lt; rw [hsb_b, htb_b] at hfu_lt; linarith
        have hju_ne_m : ju ≠ im := by
          intro hm'; rw [hm'] at hfu_lt; change sb c + tb c < 1 at hfu_lt; rw [hsb_c, htb_c] at hfu_lt; linarith
        have hju_range : 2 ≤ ju.val ∧ ju.val + 2 ≤ R.verts.length := by
          have h0 : ju.val ≠ 0 := fun h => hju_ne_0 (Fin.ext h)
          have h1 : ju.val ≠ 1 := fun h => hju_ne_1 (Fin.ext h)
          have hm' : ju.val ≠ R.verts.length - 1 := fun h => hju_ne_m (Fin.ext h)
          omega
        have hju_out : sb (R.v ju) < 0 ∨ tb (R.v ju) < 0 := by
          by_contra h; push Not at h
          have hmemS : ju ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hju_range.1, hju_range.2, h.1, h.2, le_of_lt hfu_lt⟩
          rw [hSne] at hmemS; simp at hmemS
        exact hwalk_to_legs j hj1 hjl z (R.v ju) (by linarith) (by linarith) (le_of_eq hfz)
          hfu_lt hju_out hseg_sub
      · push Not at hlt1
        have hnot_in_open : ∀ ju : Fin R.verts.length, 2 ≤ ju.val → ju.val + 2 ≤ R.verts.length →
            fb (R.v ju) = 1 → tb (R.v ju) < 0 ∨ 1 < tb (R.v ju) := by
          intro ju h2 hm' hfu1
          by_contra h; push Not at h
          have hmemS : ju ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h2, hm', by unfold fb at hfu1; linarith, h.1, le_of_eq hfu1⟩
          rw [hSne] at hmemS; simp at hmemS
        rcases eq_or_lt_of_le hr0 with rfl | hr0'
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hr_eq
          have hj_ne_1 : j ≠ i1 := by intro h; subst h; rw [hr_eq, htb_b] at htz; linarith
          have hj_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
            have h1 : j.val ≠ 1 := fun h => hj_ne_1 (Fin.ext h); omega
          have hmemS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj_range.1, hj_range.2, by rw [← hr_eq]; linarith, by rw [← hr_eq]; linarith,
              by rw [← hr_eq, hfz]⟩
          rw [hSne] at hmemS; simp at hmemS
        · rcases eq_or_lt_of_le hr1 with rfl | hr1'
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hr_eq
            have hnj_ne_m : R.next j ≠ im := by intro h; rw [h] at hr_eq; rw [hr_eq, hsb_c] at hsz; linarith
            have hnj_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
              have hval : (R.next j).val = j.val + 1 := by
                simp [SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)]
              have hm' : (R.next j).val ≠ R.verts.length - 1 := fun h => hnj_ne_m (Fin.ext h)
              omega
            have hmemS : R.next j ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hnj_range.1, hnj_range.2, by rw [← hr_eq]; linarith, by rw [← hr_eq]; linarith,
                by rw [← hr_eq, hfz]⟩
            rw [hSne] at hmemS; simp at hmemS
          · have hboth := convex_comb_eq_one_both hr0' hr1' hlt1.1 hlt1.2 hfz_comb
            have hfp1 : fb (R.v j) = 1 := hboth.1
            have hfq1 : fb (R.v (R.next j)) = 1 := hboth.2
            have htz_comb : (1 - r) * tb (R.v j) + r * tb (R.v (R.next j)) = rz := by
              rw [← htb_aff, ← hr_eq, htz]
            have hline_pt : ∀ (p q : Plane), fb p = 1 → fb q = 1 →
                (tb p ≤ 0 → 0 ≤ tb q → tb p < tb q → b ∈ closedSeg p q) ∧
                (tb q ≤ 0 → 0 ≤ tb p → tb q < tb p → b ∈ closedSeg p q) ∧
                (tb p ≤ 1 → 1 ≤ tb q → tb p < tb q → c ∈ closedSeg p q) ∧
                (tb q ≤ 1 → 1 ≤ tb p → tb q < tb p → c ∈ closedSeg p q) := by
              intro p q hfp hfq
              have hpt : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
                  ∀ (val : ℝ), (1 - lam) * tb p + lam * tb q = val →
                  (val = 0 → b ∈ closedSeg p q) ∧ (val = 1 → c ∈ closedSeg p q) := by
                intro lam hl0 hl1 val hval
                set w := (1 - lam) • p + lam • q
                have hfw : fb w = 1 := by rw [hfb_aff, hfp, hfq]; ring
                have htw : tb w = val := by rw [htb_aff, hval]
                have hsw : sb w = 1 - val := by unfold fb at hfw; linarith
                constructor
                · intro hv0
                  have hw_eq : w = b := by
                    have := hrecon w; rw [hsw, htw, hv0] at this; simpa using this
                  exact ⟨lam, hl0, hl1, hw_eq.symm⟩
                · intro hv1
                  have hw_eq : w = c := by
                    have := hrecon w; rw [hsw, htw, hv1] at this; simpa using this
                  exact ⟨lam, hl0, hl1, hw_eq.symm⟩
              refine ⟨fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_, fun h1 h2 hlt => ?_⟩
              · exact (hpt ((-tb p) / (tb q - tb p)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 0
                  (by field_simp [show tb q - tb p ≠ 0 by linarith]; ring)).1 rfl
              · exact (hpt (tb p / (tb p - tb q)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 0
                  (by field_simp [show tb p - tb q ≠ 0 by linarith]; ring)).1 rfl
              · exact (hpt ((1 - tb p) / (tb q - tb p)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 1
                  (by field_simp [show tb q - tb p ≠ 0 by linarith]; ring)).2 rfl
              · exact (hpt ((tb p - 1) / (tb p - tb q)) (div_nonneg (by linarith) (by linarith))
                  ((div_le_one (by linarith)).mpr (by linarith)) 1
                  (by field_simp [show tb p - tb q ≠ 0 by linarith]; ring)).2 rfl
            have hlp := hline_pt (R.v j) (R.v (R.next j)) hfp1 hfq1
            by_cases hj_is1 : j = i1
            · have hq_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
                have : (R.next j).val = 2 := by
                  simp [hj_is1, i1, SimplePoly.next, Nat.mod_eq_of_lt (show 2 < R.verts.length by omega)]
                omega
              have htb_p : tb (R.v j) = 0 := by rw [hj_is1]; exact htb_b
              rcases hnot_in_open (R.next j) hq_range.1 hq_range.2 hfq1 with hqlt | hqgt
              · exact convex_comb_le_zero_contra hr0' hr1' hrz0 (le_of_eq htb_p) (le_of_lt hqlt) htz_comb
              · have hc_mem : c ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.2.2.1 (by linarith) (le_of_lt hqgt) (by linarith)
                rcases (R.v_mem_edge_iff im j).mp hc_mem with h | h
                · have := congrArg Fin.val h; simp [im, hj_is1, i1] at this; omega
                · have := congrArg Fin.val h; simp [im] at this; omega
            · by_cases hnj_ism : R.next j = im
              · have hp_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
                  have h1 : j.val ≠ 1 := fun h => hj_is1 (Fin.ext h); omega
                have htb_q : tb (R.v (R.next j)) = 1 := by rw [hnj_ism]; exact htb_c
                rcases hnot_in_open j hp_range.1 hp_range.2 hfp1 with hplt | hpgt
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.1 (le_of_lt hplt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · rw [hnj_ism] at h; have := congrArg Fin.val h; simp [i1, im] at this; omega
                · exact convex_comb_ge_one_contra hr0' hr1' hrz1 (le_of_lt hpgt) (le_of_eq htb_q.symm) htz_comb
              · have hp_range : 2 ≤ j.val ∧ j.val + 2 ≤ R.verts.length := by
                  have h1 : j.val ≠ 1 := fun h => hj_is1 (Fin.ext h); omega
                have hq_range : 2 ≤ (R.next j).val ∧ (R.next j).val + 2 ≤ R.verts.length := by
                  have hval : (R.next j).val = j.val + 1 := by
                    simp [SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 < R.verts.length by omega)]
                  have hm' : (R.next j).val ≠ R.verts.length - 1 := fun h => hnj_ism (Fin.ext h)
                  omega
                rcases hnot_in_open j hp_range.1 hp_range.2 hfp1 with hplt | hpgt <;>
                rcases hnot_in_open (R.next j) hq_range.1 hq_range.2 hfq1 with hqlt | hqgt
                · exact convex_comb_le_zero_contra hr0' hr1' hrz0 (le_of_lt hplt) (le_of_lt hqlt) htz_comb
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.1 (le_of_lt hplt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · have := congrArg Fin.val h; simp [i1] at this; omega
                · have hb_mem : b ∈ closedSeg (R.v j) (R.v (R.next j)) := hlp.2.1 (le_of_lt hqlt) (by linarith) (by linarith)
                  rcases (R.v_mem_edge_iff i1 j).mp hb_mem with h | h
                  · exact hj_is1 h.symm
                  · have := congrArg Fin.val h; simp [i1] at this; omega
                · exact convex_comb_ge_one_contra hr0' hr1' hrz1 (le_of_lt hpgt) (le_of_lt hqgt) htz_comb
    -- Midpoint of [b, c] has `inPoly R mid_bc = true` via closed segment from z_in ∈ T(1) to mid_bc!
    have hbc_in : inPoly R ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) = true := by
      set mid_bc := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c
      have hm_aff : mid_bc = (1 - (1 / 2 : ℝ)) • b + (1 / 2 : ℝ) • c := by
        ext coord; simp only [mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      set z_in := (1 / 2 : ℝ) • a + (1 / 4 : ℝ) • b + (1 / 4 : ℝ) • c
      have hz_in_s : sb z_in = 1 / 4 := by
        have : z_in = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • mid_bc := by
          ext coord; simp only [z_in, mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, hsb_aff, hsb_a, hm_aff, hsb_aff, hsb_b, hsb_c]; ring
      have hz_in_t : tb z_in = 1 / 4 := by
        have : z_in = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • mid_bc := by
          ext coord; simp only [z_in, mid_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, htb_aff, htb_a, hm_aff, htb_aff, htb_b, htb_c]; ring
      have hz_in_val : inPoly R z_in = true :=
        hT.2 z_in (by linarith) (by linarith) (by change sb z_in + tb z_in < 1; linarith)
      rw [← hz_in_val]
      apply inPoly_segment_inv R
      rw [Set.disjoint_left]
      intro y ⟨lam, hl0, hl1, hy⟩
      rcases eq_or_lt_of_le hl0 with rfl | hl0'
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy
        rw [hy]
        exact Set.disjoint_left.mp hbc_disj ⟨1 / 2, by norm_num, by norm_num, hm_aff⟩
      · rw [hy]
        have hsb_m : sb mid_bc = 1 / 2 := by rw [hm_aff, hsb_aff, hsb_b, hsb_c]; ring
        have htb_m : tb mid_bc = 1 / 2 := by rw [hm_aff, htb_aff, htb_b, htb_c]; ring
        apply hT.1
        · rw [hsb_aff, hz_in_s, hsb_m]; linarith
        · rw [htb_aff, hz_in_t, htb_m]; linarith
        · rw [hfb_aff]; change (1 - lam) * (sb mid_bc + tb mid_bc) + lam * (sb z_in + tb z_in) < 1
          rw [hz_in_s, hz_in_t, hsb_m, htb_m]; linarith
    -- Rotate R by 1 to Q so [Q.v 0, Q.v (m-2)] = [b, c] and Q.v (m-1) = a!
    set Q := rotatePoly R 1
    have hQ_len : Q.verts.length = R.verts.length := List.length_rotate R.verts 1
    have hQ_L : leftSideVal Q = true := by rw [rotatePoly_leftSideVal, hR_L]
    have hQ_sum : angleSum Q = angleSum P := by rw [rotatePoly_angleSum, hR_sum]
    have hQ_v0 : Q.v ⟨0, by omega⟩ = b := by
      rw [rotatePoly_v]; simp [b, i1, Nat.mod_eq_of_lt (show 1 < R.verts.length by omega)]
    have hQ_vm2 : Q.v ⟨Q.verts.length - 2, by omega⟩ = c := by
      rw [rotatePoly_v]; congr 1; ext
      simp [im, hQ_len, Nat.mod_eq_of_lt (show R.verts.length - 2 + 1 < R.verts.length by omega)]; omega
    have hQ_vm1 : Q.v ⟨Q.verts.length - 1, by omega⟩ = a := by
      rw [rotatePoly_v]; congr 1; ext
      simp [i0, hQ_len, show R.verts.length - 1 + 1 = R.verts.length by omega]
    have hQ_bd : Q.boundary = R.boundary := by
      have hqv : ∀ k : Fin Q.verts.length,
          Q.v k = R.v ⟨(k.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ :=
        fun k => rotatePoly_v R 1 k
      ext z; simp only [SimplePoly.boundary, Set.mem_iUnion]
      constructor
      · rintro ⟨idx, hz⟩
        refine ⟨⟨(idx.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [hqv idx, hqv (Q.next idx)] at hz
        have hstep : R.next ⟨(idx.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ =
            ⟨((Q.next idx).val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [SimplePoly.next, hQ_len]
        rwa [hstep]
      · rintro ⟨idx, hz⟩
        set idx' : Fin Q.verts.length := ⟨(idx.val + R.verts.length - 1) % Q.verts.length, Nat.mod_lt _ (by omega)⟩
        refine ⟨idx', ?_⟩
        rw [hqv idx', hqv (Q.next idx')]
        have hidx1 : (idx'.val + 1) % R.verts.length = idx.val := by
          dsimp only [idx']; rw [hQ_len, Nat.add_mod ((idx.val + R.verts.length - 1) % R.verts.length),
            Nat.mod_mod, ← Nat.add_mod,
            show idx.val + R.verts.length - 1 + 1 = idx.val + R.verts.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        have hidx2 : ((Q.next idx').val + 1) % R.verts.length = (idx.val + 1) % R.verts.length := by
          simp only [SimplePoly.next, hQ_len]
          rw [hidx1]
        have h1 : (⟨(idx'.val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin R.verts.length) = idx :=
          Fin.ext hidx1
        have h2 : (⟨((Q.next idx').val + 1) % R.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin R.verts.length) =
            R.next idx := Fin.ext hidx2
        rwa [h1, h2]
    have hQ_diag_disj : Disjoint (openSeg (Q.v ⟨0, by omega⟩) (Q.v ⟨Q.verts.length - 2, by omega⟩)) Q.boundary := by
      rw [hQ_v0, hQ_vm2, hQ_bd]; exact hbc_disj
    have hQ_diag_in : inPoly Q ((1 / 2 : ℝ) • Q.v ⟨0, by omega⟩ + (1 / 2 : ℝ) • Q.v ⟨Q.verts.length - 2, by omega⟩) =
        leftSideVal Q := by
      rw [hQ_v0, hQ_vm2, rotatePoly_inPoly, hQ_L]; exact hbc_in
    obtain ⟨Q₁, Q₂, hlen1, hlen2, _, hQ2_v0, hQ2_vpos, _, _, hQ2_ang_ge2, hleft_eq, hsum_eq⟩ :=
      splitPoly_exists Q (by omega) (k := Q.verts.length - 2) (by omega) (by omega) hQ_diag_disj hQ_diag_in
    have hQ2_len3 : Q₂.verts.length = 3 := by omega
    have hQ2_v2 : Q₂.v ⟨2, by omega⟩ = a := by
      rw [hQ2_vpos ⟨2, by omega⟩ (by dsimp only; omega)]
      have hidx : (⟨Q.verts.length - 2 + 2 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, hQ_vm1]
    have hQ2_lex : ∀ j : Fin Q₂.verts.length, j ≠ ⟨2, by omega⟩ → lexLt (Q₂.v ⟨2, by omega⟩) (Q₂.v j) := by
      intro j hj
      have hj_lt3 : j.val < 3 := by omega
      have hj_ne2 : j.val ≠ 2 := fun h => hj (Fin.ext h)
      rw [hQ2_v2]
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this, hQ2_v0, hQ_v0]
        exact hR_lex i1 (fun h => by have := congrArg Fin.val h; simp [i1] at this)
      · have hj1 : j.val = 1 := by omega
        have : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [this, hQ2_vpos _ (by dsimp only; omega)]
        have hidx : (⟨Q.verts.length - 2 + 1 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 2, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx, hQ_vm2]
        exact hR_lex im (fun h => by have hv := congrArg Fin.val h; simp only [im, i0] at hv; omega)
    have hQ2_ang2 : Q₂.polyAngle ⟨2, by omega⟩ = R.polyAngle i0 := by
      rw [hQ2_ang_ge2 ⟨2, by omega⟩ (by dsimp only; omega)]
      have hidx : (⟨Q.verts.length - 2 + 2 - 1, by omega⟩ : Fin Q.verts.length) = ⟨Q.verts.length - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, rotatePoly_polyAngle]
      congr 1; ext; simp [i0, hQ_len, show R.verts.length - 1 + 1 = R.verts.length by omega]
    have hQ2_L : leftSideVal Q₂ = true :=
      (lexMin_angle_ne_pi_and_leftSideVal Q₂ hQ2_lex).2.mpr (by rw [hQ2_ang2]; exact hR_ang0_lt_pi)
    have hQ1_L : leftSideVal Q₁ = true := (hleft_eq hQ_L).trans hQ2_L
    exact ⟨Q₁, Q₂, by omega, by omega, by omega, hQ1_L, hQ2_L, by rw [← hQ_sum, hsum_eq]⟩

/-- **Theorem P1a (CCW Polygon Angle Sum):** Every simple `m`-gon with `leftSideVal P = true`
(bounded interior on the left) satisfies `∑_{i} polyAngle P i = (m - 2) * π`. -/
theorem polygon_angle_sum_of_leftSideVal_true (P : SimplePoly) (hL : leftSideVal P = true) :
    angleSum P = ((P.verts.length : ℝ) - 2) * Real.pi := by
  suffices h : ∀ (n : ℕ) (Q : SimplePoly), Q.verts.length = n → leftSideVal Q = true →
      angleSum Q = ((n : ℝ) - 2) * Real.pi from h P.verts.length P rfl hL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hlen hQL
    have hn3 : 3 ≤ n := by rw [← hlen]; exact Q.len_ge
    by_cases hn_eq : n = 3
    · subst hn_eq
      rw [polygon_angle_sum_three Q hlen hQL]
      norm_num
    · have hm4 : 4 ≤ Q.verts.length := by omega
      obtain ⟨P₁, P₂, hl1, hl2, hsum_len, hL1, hL2, hang⟩ := exists_ccw_diagonal_split Q hm4 hQL
      have h1 := ih P₁.verts.length (by omega) P₁ rfl hL1
      have h2 := ih P₂.verts.length (by omega) P₂ rfl hL2
      have hcast : (P₁.verts.length : ℝ) + (P₂.verts.length : ℝ) = (n : ℝ) + 2 := by
        exact_mod_cast (by omega : P₁.verts.length + P₂.verts.length = n + 2)
      rw [hang, h1, h2]
      linear_combination hcast * Real.pi

/-- **Theorem P1b (CW Polygon Angle Sum):** Every simple `m`-gon with `leftSideVal P = false`
(unbounded exterior on the left) satisfies `∑_{i} polyAngle P i = (m + 2) * π`. -/
theorem polygon_angle_sum_of_leftSideVal_false (P : SimplePoly) (hL : leftSideVal P = false) :
    angleSum P = ((P.verts.length : ℝ) + 2) * Real.pi := by
  have hrev_L : leftSideVal (reversePoly P) = true := by
    rw [reversePoly_leftSideVal, hL]; rfl
  have hrev_sum := polygon_angle_sum_of_leftSideVal_true (reversePoly P) hrev_L
  rw [reversePoly_angleSum] at hrev_sum
  have hlen : (reversePoly P).verts.length = P.verts.length := List.length_reverse
  rw [hlen] at hrev_sum
  linarith

/-- **Theorem P1 (Simple Polygon Angle-Sum Dichotomy):**
For EVERY simple polygon `P` with `m ≥ 3` vertices:
- `leftSideVal P = true  → angleSum P = (m - 2) * π`
- `leftSideVal P = false → angleSum P = (m + 2) * π` -/
theorem polygon_angle_sum_dichotomy (P : SimplePoly) :
    (leftSideVal P = true ∧ angleSum P = ((P.verts.length : ℝ) - 2) * Real.pi) ∨
    (leftSideVal P = false ∧ angleSum P = ((P.verts.length : ℝ) + 2) * Real.pi) := by
  cases h : leftSideVal P
  · exact Or.inr ⟨rfl, polygon_angle_sum_of_leftSideVal_false P h⟩
  · exact Or.inl ⟨rfl, polygon_angle_sum_of_leftSideVal_true P h⟩

end Erdos1066.Lower5_19.PolygonalJordan

