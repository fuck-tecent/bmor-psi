import Conjectures.Erdos.P1066.Lower519CirclePack
import Mathlib.Topology.Connected.PathConnected


section

/-!
# Polygonal Jordan Separation, Simple-Polygon Angle Sum, and Outer-Face Walk (`T-AB`)

Zero-`sorri`, zero-`hostDecide`, pure Euclidean formalization of the planar topological
foundations needed for Appendix A (Lemmas A.1, A.3–A.6) of `PROOF_5_19.md`:

1. **Straight-line penny-graph planarity (`penny_edges_disjoint_aux`, `penny_edges_share_endpoint`):**
   Any two vertex-disjoint unit-distance edges in a penny point set have disjoint closed
   segments, and any two edges sharing an endpoint meet only at that endpoint.
2. **Zero-trig polygonal Jordan parity (`inPoly : SimplePoly → Plane → Bool`):**
   Defined by half-open East-ray crossing parity (`crossesRay`). Via a pointwise vertex-flip
   telescoping identity (`crossesRay_flip_eq_vertFlip`), `inPoly P` is proved locally constant
   on the entire complement `(P.boundary)ᶜ` — hence constant on every connected subset /
   segment disjoint from `P.boundary` — with zero branch cuts and zero generic perturbations.
3. **Left/Right side constancy (`leftSideVal`, `rightSideVal`, `rightSideVal_eq_not_leftSideVal`):**
   Local corner sector connectedness around every vertex of `P` proves `inPoly P` is constant
   across the entire left side of `P` and takes the opposite constant across the entire right
   side of `P`, with `leftSideVal P = true ↔ polyAngle P i_lexMin < π`.
4. **Companion modules in Pillar I:**
   - `Erdos1066.Lower5_19_PolygonAngleSum`: `splitPoly_exists`, `polygon_angle_sum_of_leftSideVal_true`,
     `polygon_angle_sum_of_leftSideVal_false`, and `polygon_angle_sum_dichotomy`.
   - `Erdos1066.Lower5_19_OuterFace`: `OuterBoundary`, `exists_outer_boundary`, and
     `chord_curvature_bound`.
-/

namespace Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: 2D Vector Algebra, Normalized Directions, `ccwAngle`, and Penny-Edge Disjointness -/

/-- 2D determinant / signed cross product `u × v = u₀ v₁ - u₁ v₀`. -/
noncomputable def cross2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- 2D dot product `u · v = u₀ v₀ + u₁ v₁`. -/
noncomputable def dot2 (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

/-- `+90°` counterclockwise rotation `(-u₁, u₀)` on `Plane`. -/
noncomputable def rot90 (u : Plane) : Plane := !₂[-(u 1), u 0]

/-- Unit direction vector from `p` to `q`: `(1 / dist p q) • (q - p)`. -/
noncomputable def dirVec (p q : Plane) : Plane := (1 / dist p q) • (q - p)

/-- Counterclockwise angle in `[0, 2π)` from unit vector `u` to unit vector `v`. -/
noncomputable def ccwAngle (u v : Plane) : ℝ :=
  if 0 ≤ unitAngle v - unitAngle u then unitAngle v - unitAngle u
  else unitAngle v - unitAngle u + 2 * Real.pi

/-- Closed straight-line segment `[a, b]` in `Plane`. -/
def closedSeg (a b : Plane) : Set Plane :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • a + t • b}

/-- Open straight-line segment `(a, b)` in `Plane`. -/
def openSeg (a b : Plane) : Set Plane :=
  {z | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • a + t • b}

lemma cross2_self (u : Plane) : cross2 u u = 0 := by unfold cross2; ring
lemma cross2_anticomm (u v : Plane) : cross2 u v = -cross2 v u := by unfold cross2; ring
lemma cross2_neg_left (u v : Plane) : cross2 (-u) v = -cross2 u v := by
  simp [cross2]; ring
lemma cross2_neg_right (u v : Plane) : cross2 u (-v) = -cross2 u v := by
  simp [cross2]; ring
lemma cross2_smul_left (c : ℝ) (u v : Plane) : cross2 (c • u) v = c * cross2 u v := by
  simp [cross2]; ring
lemma cross2_smul_right (c : ℝ) (u v : Plane) : cross2 u (c • v) = c * cross2 u v := by
  simp [cross2]; ring
lemma cross2_add_left (u₁ u₂ v : Plane) : cross2 (u₁ + u₂) v = cross2 u₁ v + cross2 u₂ v := by
  simp [cross2]; ring
lemma cross2_add_right (u v₁ v₂ : Plane) : cross2 u (v₁ + v₂) = cross2 u v₁ + cross2 u v₂ := by
  simp [cross2]; ring
lemma cross2_sub_left (u₁ u₂ v : Plane) : cross2 (u₁ - u₂) v = cross2 u₁ v - cross2 u₂ v := by
  simp [cross2]; ring
lemma cross2_sub_right (u v₁ v₂ : Plane) : cross2 u (v₁ - v₂) = cross2 u v₁ - cross2 u v₂ := by
  simp [cross2]; ring

lemma dot2_comm (u v : Plane) : dot2 u v = dot2 v u := by unfold dot2; ring
lemma dot2_neg_left (u v : Plane) : dot2 (-u) v = -dot2 u v := by simp [dot2]; ring
lemma dot2_neg_right (u v : Plane) : dot2 u (-v) = -dot2 u v := by simp [dot2]; ring
lemma dot2_smul_left (c : ℝ) (u v : Plane) : dot2 (c • u) v = c * dot2 u v := by
  simp [dot2]; ring
lemma dot2_smul_right (c : ℝ) (u v : Plane) : dot2 u (c • v) = c * dot2 u v := by
  simp [dot2]; ring
lemma dot2_add_right (u v₁ v₂ : Plane) : dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  simp [dot2]; ring
lemma dot2_sub_right (u v₁ v₂ : Plane) : dot2 u (v₁ - v₂) = dot2 u v₁ - dot2 u v₂ := by
  simp [dot2]; ring
lemma dot2_self_eq_dist_sq (p q : Plane) : dot2 (q - p) (q - p) = dist p q ^ 2 := by
  rw [plane_dist_sq]; simp [dot2]; ring

lemma rot90_coords (u : Plane) : rot90 u 0 = -(u 1) ∧ rot90 u 1 = u 0 := by
  simp [rot90]

lemma rot90_unit {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    rot90 u 0 ^ 2 + rot90 u 1 ^ 2 = 1 := by
  simp [rot90]; linarith

lemma cross2_self_rot90 (u : Plane) : cross2 u (rot90 u) = u 0 ^ 2 + u 1 ^ 2 := by
  simp [cross2, rot90]; ring

lemma dot2_self_rot90 (u : Plane) : dot2 u (rot90 u) = 0 := by
  simp [dot2, rot90]; ring

lemma dirVec_unit {p q : Plane} (hne : p ≠ q) :
    dirVec p q 0 ^ 2 + dirVec p q 1 ^ 2 = 1 := by
  have hd : 0 < dist p q := dist_pos.mpr hne
  have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = dist p q ^ 2 := by
    rw [plane_dist_sq]; ring
  simp only [dirVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt hd]
  linarith

lemma dirVec_symm (p q : Plane) : dirVec q p = -dirVec p q := by
  ext i
  simp [dirVec, dist_comm, sub_eq_add_neg]

lemma dirVec_eq_smul {p q : Plane} (hne : p ≠ q) :
    q - p = dist p q • dirVec p q := by
  have hd : dist p q ≠ 0 := ne_of_gt (dist_pos.mpr hne)
  ext i
  simp only [dirVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_div]
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

lemma neg_unit {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    (-u) 0 ^ 2 + (-u) 1 ^ 2 = 1 := by
  simp; linarith

lemma ccwAngle_mem_Ico {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    0 ≤ ccwAngle u v ∧ ccwAngle u v < 2 * Real.pi := by
  have hub := unitAngle_mem_Ico hu
  have hvb := unitAngle_mem_Ico hv
  unfold ccwAngle
  split_ifs <;> constructor <;> linarith

lemma ccwAngle_self (u : Plane) : ccwAngle u u = 0 := by
  simp [ccwAngle]

lemma ccwAngle_eq_zero_iff {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ccwAngle u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hub := unitAngle_mem_Ico hu
    have hvb := unitAngle_mem_Ico hv
    unfold ccwAngle at h
    split_ifs at h with hd
    · exact unit_eq_of_unitAngle_eq hu hv (by linarith)
    · linarith
  · rintro rfl; exact ccwAngle_self u

lemma ccwAngle_pos_of_ne {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hne : u ≠ v) :
    0 < ccwAngle u v := by
  have hge := (ccwAngle_mem_Ico hu hv).1
  exact lt_of_le_of_ne hge (fun h => hne ((ccwAngle_eq_zero_iff hu hv).mp h.symm))

lemma ccwAngle_add_symm {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hne : u ≠ v) :
    ccwAngle u v + ccwAngle v u = 2 * Real.pi := by
  have hne_ang : unitAngle u ≠ unitAngle v :=
    fun h => hne (unit_eq_of_unitAngle_eq hu hv h)
  unfold ccwAngle
  rcases lt_or_gt_of_ne hne_ang with hlt | hgt
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring

lemma cos_ccwAngle {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Real.cos (ccwAngle u v) = dot2 u v := by
  unfold ccwAngle
  split_ifs
  · rw [Real.cos_sub, cos_unitAngle hv, cos_unitAngle hu, sin_unitAngle hv, sin_unitAngle hu]
    unfold dot2; ring
  · rw [Real.cos_add_two_pi, Real.cos_sub, cos_unitAngle hv, cos_unitAngle hu,
      sin_unitAngle hv, sin_unitAngle hu]
    unfold dot2; ring

lemma sin_ccwAngle {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Real.sin (ccwAngle u v) = cross2 u v := by
  unfold ccwAngle
  split_ifs
  · rw [Real.sin_sub, sin_unitAngle hv, cos_unitAngle hu, cos_unitAngle hv, sin_unitAngle hu]
    unfold cross2; ring
  · rw [Real.sin_add_two_pi, Real.sin_sub, sin_unitAngle hv, cos_unitAngle hu,
      cos_unitAngle hv, sin_unitAngle hu]
    unfold cross2; ring

lemma ccwAngle_lt_pi_iff {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    (0 < ccwAngle u v ∧ ccwAngle u v < Real.pi) ↔ 0 < cross2 u v := by
  have hb := ccwAngle_mem_Ico hu hv
  rw [← sin_ccwAngle hu hv]
  constructor
  · rintro ⟨h0, hpi⟩
    exact Real.sin_pos_of_pos_of_lt_pi h0 hpi
  · intro hpos
    have h0 : 0 < ccwAngle u v := by
      by_contra h; push Not at h
      have heq : ccwAngle u v = 0 := le_antisymm h hb.1
      rw [heq, Real.sin_zero] at hpos; linarith
    have hpi : ccwAngle u v < Real.pi := by
      by_contra h; push Not at h
      have hle : Real.sin (ccwAngle u v) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle u v - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
    exact ⟨h0, hpi⟩

lemma ccwAngle_gt_pi_iff {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Real.pi < ccwAngle u v ↔ cross2 u v < 0 := by
  have hb := ccwAngle_mem_Ico hu hv
  rw [← sin_ccwAngle hu hv]
  constructor
  · intro hgt
    have := Real.sin_pos_of_pos_of_lt_pi (x := ccwAngle u v - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith
  · intro hneg
    by_contra hle; push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 hle
    linarith

lemma ccwAngle_eq_pi_iff {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ccwAngle u v = Real.pi ↔ v = -u := by
  constructor
  · intro h
    have hcos := cos_ccwAngle hu hv
    have hsin := sin_ccwAngle hu hv
    rw [h, Real.cos_pi] at hcos
    rw [h, Real.sin_pi] at hsin
    unfold dot2 at hcos; unfold cross2 at hsin
    have hsq : (v 0 + u 0) ^ 2 + (v 1 + u 1) ^ 2 = 0 := by
      have : (v 0 + u 0) ^ 2 + (v 1 + u 1) ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2) + (u 0 ^ 2 + u 1 ^ 2) + 2 * (u 0 * v 0 + u 1 * v 1) := by ring
      linarith
    have h0 : v 0 + u 0 = 0 := by nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1)]
    have h1 : v 1 + u 1 = 0 := by nlinarith [sq_nonneg (v 0 + u 0), sq_nonneg (v 1 + u 1)]
    ext i; fin_cases i
    · change v 0 = -u 0; linarith
    · change v 1 = -u 1; linarith
  · rintro rfl
    have hcos := cos_ccwAngle hu (neg_unit hu)
    have hsin := sin_ccwAngle hu (neg_unit hu)
    have hdot : dot2 u (-u) = -1 := by simp [dot2]; linarith
    have hcross : cross2 u (-u) = 0 := by simp [cross2]; ring
    rw [hdot] at hcos; rw [hcross] at hsin
    have hb := ccwAngle_mem_Ico hu (neg_unit hu)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases h0 : ccwAngle u (-u) = 0
      · rw [h0, Real.cos_zero] at hcos; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hb.1 (Ne.symm h0)) hlt
        linarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := ccwAngle u (-u) - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith

lemma ccwAngle_add {u v w : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (hle : ccwAngle u v ≤ ccwAngle u w) :
    ccwAngle u v + ccwAngle v w = ccwAngle u w := by
  have hub := unitAngle_mem_Ico hu
  have hvb := unitAngle_mem_Ico hv
  have hwb := unitAngle_mem_Ico hw
  unfold ccwAngle at hle ⊢
  split_ifs at hle ⊢ <;> linarith

/-- Rotation-invariant additivity across `-u`: if `0 < ccwAngle u v < π`, then
`ccwAngle u v + ccwAngle v (-u) = π`. -/
lemma ccwAngle_add_neg {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hle : ccwAngle u v ≤ Real.pi) :
    ccwAngle u v + ccwAngle v (-u) = Real.pi := by
  have hpi := (ccwAngle_eq_pi_iff hu (neg_unit hu)).mpr rfl
  rw [← hpi]
  exact ccwAngle_add hu hv (neg_unit hu) (by linarith)

/-- **8-line CCW Triangle Angle Sum:** For any CCW non-degenerate triangle `(a, b, c)`
(`0 < cross2 (b - a) (c - a)`), the three interior angles sum to `π`. -/
theorem triangle_angle_sum_ccw {a b c : Plane}
    (hccw : 0 < cross2 (b - a) (c - a)) :
    ccwAngle (dirVec a b) (dirVec a c) +
    ccwAngle (dirVec b c) (dirVec b a) +
    ccwAngle (dirVec c a) (dirVec c b) = Real.pi := by
  have hab : a ≠ b := by intro h; subst h; simp [cross2] at hccw
  have hbc : b ≠ c := by
    intro h; subst h
    have : cross2 (b - a) (b - a) = 0 := cross2_self _
    linarith
  have hca : c ≠ a := by
    intro h; subst h; simp [cross2] at hccw
  set u₁ := dirVec a b
  set u₂ := dirVec b c
  set u₃ := dirVec c a
  have hu₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := dirVec_unit hab
  have hu₂ : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := dirVec_unit hbc
  have hu₃ : u₃ 0 ^ 2 + u₃ 1 ^ 2 = 1 := dirVec_unit hca
  have hcross12 : 0 < cross2 u₁ u₂ := by
    have hcb : c - b = (c - a) - (b - a) := by abel
    have hdet : cross2 (b - a) (c - b) = cross2 (b - a) (c - a) := by
      rw [hcb, cross2_sub_right, cross2_self]; ring
    simp only [u₁, u₂, dirVec, cross2_smul_left, cross2_smul_right, hdet]
    positivity [dist_pos.mpr hab, dist_pos.mpr hbc]
  have hcross23 : 0 < cross2 u₂ u₃ := by
    have hdet : cross2 (c - b) (a - c) = cross2 (b - a) (c - a) := by
      unfold cross2; simp; ring
    simp only [u₂, u₃, dirVec, cross2_smul_left, cross2_smul_right, hdet]
    positivity [dist_pos.mpr hbc, dist_pos.mpr hca]
  have hcross31 : 0 < cross2 u₃ u₁ := by
    have hdet : cross2 (a - c) (b - a) = cross2 (b - a) (c - a) := by
      unfold cross2; simp; ring
    simp only [u₃, u₁, dirVec, cross2_smul_left, cross2_smul_right, hdet]
    positivity [dist_pos.mpr hca, dist_pos.mpr hab]
  have h12 := (ccwAngle_lt_pi_iff hu₁ hu₂).mpr hcross12
  have h23 := (ccwAngle_lt_pi_iff hu₂ hu₃).mpr hcross23
  have h31 := (ccwAngle_lt_pi_iff hu₃ hu₁).mpr hcross31
  have hturn : ccwAngle u₁ u₂ + ccwAngle u₂ u₃ + ccwAngle u₃ u₁ = 2 * Real.pi := by
    have h1 := h12.1; have h1' := h12.2
    have h2 := h23.1; have h2' := h23.2
    have h3 := h31.1; have h3' := h31.2
    unfold ccwAngle at h1 h1' h2 h2' h3 h3' ⊢
    split_ifs at h1 h1' h2 h2' h3 h3' ⊢ <;> linarith
  have ha : ccwAngle u₁ (dirVec a c) = Real.pi - ccwAngle u₃ u₁ := by
    rw [dirVec_symm c a]
    have := ccwAngle_add_neg hu₃ hu₁ (le_of_lt h31.2)
    linarith
  have hb : ccwAngle u₂ (dirVec b a) = Real.pi - ccwAngle u₁ u₂ := by
    rw [dirVec_symm a b]
    have := ccwAngle_add_neg hu₁ hu₂ (le_of_lt h12.2)
    linarith
  have hc : ccwAngle u₃ (dirVec c b) = Real.pi - ccwAngle u₂ u₃ := by
    rw [dirVec_symm b c]
    have := ccwAngle_add_neg hu₂ hu₃ (le_of_lt h23.2)
    linarith
  linarith

/-- **Straight-Line Penny-Graph Planarity (Closed Segments):**
1. Any two vertex-disjoint unit-distance edges in a penny point set have disjoint closed segments.
2. Any two distinct unit-distance edges sharing an endpoint `a` meet ONLY at `{a}`. -/
lemma penny_edges_disjoint_aux {a b c d : Plane}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : 1 ≤ dist a c) (had : 1 ≤ dist a d) (hbc : 1 ≤ dist b c) (hbd : 1 ≤ dist b d)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d) (hne_bc : b ≠ c) (hne_bd : b ≠ d) :
    Disjoint (closedSeg a b) (closedSeg c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, ht0, ht1, hzab⟩ ⟨s, hs0, hs1, hzcd⟩
  -- Helper: if t ≤ 1/2 and s ≤ 1/2 with 1 ≤ dist u v and v ≠ w, contradiction!
  have half_contra : ∀ {u v w x : Plane} {p q : ℝ},
      dist u v = 1 → dist w x = 1 → 1 ≤ dist u w → v ≠ w →
      0 ≤ p → p ≤ 1 / 2 → 0 ≤ q → q ≤ 1 / 2 →
      z = (1 - p) • u + p • v → z = (1 - q) • w + q • x → False := by
    intro u v w x p q huv hwx huw hvw hp0 hp1 hq0 hq1 hzu hzw
    have hdu : dist u z = p := by
      have hsub : z - u = p • (v - u) := by
        rw [hzu]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hp0, ← dist_eq_norm,
        dist_comm, huv, mul_one]
    have hdw : dist z w = q := by
      have hsub : z - w = q • (x - w) := by
        rw [hzw]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hq0, ← dist_eq_norm,
        dist_comm, hwx, mul_one]
    have htri := dist_triangle u z w
    have hp_eq : p = 1 / 2 := by linarith
    have hq_eq : q = 1 / 2 := by linarith
    have huw_eq : dist u w = 1 := by linarith
    have hmid0 : u 0 + v 0 = 2 * z 0 := by
      have h := congrArg (fun a : Plane => a 0) hzu
      rw [hp_eq] at h; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h; linarith
    have hmid1 : u 1 + v 1 = 2 * z 1 := by
      have h := congrArg (fun a : Plane => a 1) hzu
      rw [hp_eq] at h; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h; linarith
    have h1 : (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 = 1 / 4 := by
      have := plane_dist_sq u z; rw [hdu, hp_eq] at this; linarith
    have h2 : (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 = 1 / 4 := by
      have := plane_dist_sq z w; rw [hdw, hq_eq] at this; linarith
    have h3 : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 = 1 := by
      have := plane_dist_sq u w; rw [huw_eq] at this; linarith
    have hpar : ((z 0 - u 0) - (w 0 - z 0)) ^ 2 + ((z 1 - u 1) - (w 1 - z 1)) ^ 2 = 0 := by
      have hid : ((z 0 - u 0) - (w 0 - z 0)) ^ 2 + ((z 1 - u 1) - (w 1 - z 1)) ^ 2 =
          2 * ((z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2) + 2 * ((w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2) -
          ((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2) := by ring
      linarith
    have hx0 : (z 0 - u 0) = (w 0 - z 0) := by
      have hsq0 : ((z 0 - u 0) - (w 0 - z 0)) ^ 2 = 0 :=
        le_antisymm (by linarith [hpar, sq_nonneg ((z 1 - u 1) - (w 1 - z 1))]) (sq_nonneg _)
      have := sq_eq_zero_iff.mp hsq0; linarith
    have hy0 : (z 1 - u 1) = (w 1 - z 1) := by
      have hsq1 : ((z 1 - u 1) - (w 1 - z 1)) ^ 2 = 0 :=
        le_antisymm (by linarith [hpar, sq_nonneg ((z 0 - u 0) - (w 0 - z 0))]) (sq_nonneg _)
      have := sq_eq_zero_iff.mp hsq1; linarith
    apply hvw
    ext i; fin_cases i
    · change v 0 = w 0; linarith
    · change v 1 = w 1; linarith
  have rev_eq : ∀ {u v : Plane} {r : ℝ}, (1 - r) • u + r • v = (1 - (1 - r)) • v + (1 - r) • u := by
    intro u v r; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases ht : t ≤ 1 / 2
  · by_cases hs : s ≤ 1 / 2
    · exact half_contra (p := t) (q := s) hab hcd hac hne_bc ht0 ht hs0 hs hzab hzcd
    · push Not at hs
      exact half_contra (p := t) (q := 1 - s) hab (by rwa [dist_comm]) had hne_bd ht0 ht
        (by linarith) (by linarith) hzab (by rw [hzcd, rev_eq])
  · push Not at ht
    by_cases hs : s ≤ 1 / 2
    · exact half_contra (p := 1 - t) (q := s) (by rwa [dist_comm]) hcd hbc hne_ac
        (by linarith) (by linarith) hs0 hs (by rw [hzab, rev_eq]) hzcd
    · push Not at hs
      exact half_contra (p := 1 - t) (q := 1 - s) (by rwa [dist_comm]) (by rwa [dist_comm]) hbd hne_ad
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hzab, rev_eq]) (by rw [hzcd, rev_eq])

lemma penny_edges_share_endpoint {a b c : Plane}
    (hab : dist a b = 1) (hac : dist a c = 1) (hne : b ≠ c) :
    closedSeg a b ∩ closedSeg a c = {a} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht0, ht1, hzab⟩, ⟨s, hs0, hs1, hzac⟩⟩
    have ht_eq_s : t = s := by
      have h1 : dist a z = t := by
        have hsub : z - a = t • (b - a) := by rw [hzab]; module
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0,
          ← dist_eq_norm, dist_comm, hab, mul_one]
      have h2 : dist a z = s := by
        have hsub : z - a = s • (c - a) := by rw [hzac]; module
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs0,
          ← dist_eq_norm, dist_comm, hac, mul_one]
      linarith
    subst ht_eq_s
    by_cases h0 : t = 0
    · rw [hzab, h0]; simp
    · exfalso
      have hbc_eq : b = c := by
        have hdiff : t • (b - c) = 0 := by
          have : (1 - t) • a + t • b = (1 - t) • a + t • c := by rw [← hzab, hzac]
          have hsub : t • b - t • c = 0 := by
            have := congrArg (fun p => p - (1 - t) • a - t • c) this
            simpa [sub_eq_add_neg, add_assoc] using this
          simpa [smul_sub] using hsub
        have hbc0 : b - c = 0 := (smul_eq_zero.mp hdiff).resolve_left h0
        exact sub_eq_zero.mp hbc0
      exact hne hbc_eq
  · rintro rfl
    exact ⟨⟨0, le_rfl, zero_le_one, by simp⟩, ⟨0, le_rfl, zero_le_one, by simp⟩⟩

lemma closedSeg_symm (a b : Plane) : closedSeg a b = closedSeg b a := by
  ext z; constructor <;> rintro ⟨t, ht0, ht1, rfl⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by module⟩

lemma left_mem_closedSeg (a b : Plane) : a ∈ closedSeg a b :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

lemma right_mem_closedSeg (a b : Plane) : b ∈ closedSeg a b :=
  ⟨1, zero_le_one, le_rfl, by simp⟩

lemma isClosed_closedSeg (a b : Plane) : IsClosed (closedSeg a b) := by
  have himg : closedSeg a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc 0 1 := by
    ext z; simp only [closedSeg, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨t, ht0, ht1, rfl⟩
  rw [himg]
  exact isCompact_Icc.image (by fun_prop) |>.isClosed

/-! ## Section 2: Simple Polygons & Exact Zero-Trig Jordan Parity `inPoly : Bool` -/

/-- A simple closed polygon `P` in `ℝ²` (`m ≥ 3` distinct vertices whose edges meet ONLY at
shared endpoints of cyclically consecutive edges). Collinear vertices (`θ = π`) are permitted! -/
structure SimplePoly where
  verts : List Plane
  len_ge : 3 ≤ verts.length
  nodup : verts.Nodup
  edges_disjoint : ∀ i j : Fin verts.length,
    let ni : Fin verts.length := ⟨(i.val + 1) % verts.length, Nat.mod_lt _ (by omega)⟩
    let nj : Fin verts.length := ⟨(j.val + 1) % verts.length, Nat.mod_lt _ (by omega)⟩
    i ≠ j →
    (ni ≠ j ∧ nj ≠ i →
      Disjoint (closedSeg (verts.get i) (verts.get ni))
               (closedSeg (verts.get j) (verts.get nj))) ∧
    (ni = j →
      closedSeg (verts.get i) (verts.get ni) ∩
      closedSeg (verts.get j) (verts.get nj) = {verts.get j})

namespace SimplePoly

def len (P : SimplePoly) : ℕ := P.verts.length

def v (P : SimplePoly) (i : Fin P.verts.length) : Plane := P.verts.get i

def next (P : SimplePoly) (i : Fin P.verts.length) : Fin P.verts.length :=
  ⟨(i.val + 1) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩

def prev (P : SimplePoly) (i : Fin P.verts.length) : Fin P.verts.length :=
  ⟨(i.val + P.verts.length - 1) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩

lemma next_prev (P : SimplePoly) (i : Fin P.verts.length) : P.next (P.prev i) = i := by
  ext; simp only [next, prev]
  have hm := P.len_ge; have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]; simp [Nat.mod_eq_of_lt (show P.verts.length - 1 < P.verts.length by omega)]
    rw [show P.verts.length - 1 + 1 = P.verts.length by omega, Nat.mod_self]
  · rw [show (i.val + P.verts.length - 1) % P.verts.length = i.val - 1 by
      rw [show i.val + P.verts.length - 1 = (i.val - 1) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

lemma prev_next (P : SimplePoly) (i : Fin P.verts.length) : P.prev (P.next i) = i := by
  ext; simp only [next, prev]
  have hm := P.len_ge; have hi := i.isLt
  by_cases hl : i.val + 1 = P.verts.length
  · rw [hl, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hmod : (i.val + 1) % P.verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show i.val + 1 + P.verts.length - 1 = i.val + P.verts.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma next_ne (P : SimplePoly) (i : Fin P.verts.length) : P.next i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [next] at hv
  have hm := P.len_ge; have hi := i.isLt
  by_cases hl : i.val + 1 = P.verts.length
  · rw [hl, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma prev_ne (P : SimplePoly) (i : Fin P.verts.length) : P.prev i ≠ i := by
  intro h; apply P.next_ne (P.prev i); rw [P.next_prev, h]

lemma prev_ne_next (P : SimplePoly) (i : Fin P.verts.length) : P.prev i ≠ P.next i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [next, prev] at hv
  have hm := P.len_ge; have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    rw [Nat.mod_eq_of_lt (show 0 + 1 < P.verts.length by omega),
      Nat.mod_eq_of_lt (show 0 + P.verts.length - 1 < P.verts.length by omega)] at hv
    omega
  · have h1 : (i.val + P.verts.length - 1) % P.verts.length = i.val - 1 := by
      rw [show i.val + P.verts.length - 1 = (i.val - 1) + P.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hv
    by_cases hl : i.val + 1 = P.verts.length
    · rw [hl, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma v_inj (P : SimplePoly) {i j : Fin P.verts.length} (h : P.v i = P.v j) : i = j :=
  P.nodup.get_inj_iff.mp h

lemma v_ne_next (P : SimplePoly) (i : Fin P.verts.length) : P.v i ≠ P.v (P.next i) :=
  fun h => P.next_ne i (P.v_inj h).symm

lemma v_ne_prev (P : SimplePoly) (i : Fin P.verts.length) : P.v i ≠ P.v (P.prev i) :=
  fun h => P.prev_ne i (P.v_inj h).symm

/-- The boundary `∂P` as the union of all `m` closed edges `[v_i, v_{i+1}]`. -/
def boundary (P : SimplePoly) : Set Plane :=
  ⋃ i : Fin P.verts.length, closedSeg (P.v i) (P.v (P.next i))

lemma isClosed_boundary (P : SimplePoly) : IsClosed P.boundary :=
  isClosed_iUnion_of_finite (fun _ => isClosed_closedSeg _ _)

/-- The directed edge `[v_i, v_{i+1}]` and `[v_{i-1}, v_i]` meet ONLY at `v_i`. -/
lemma adj_edges_inter (P : SimplePoly) (i : Fin P.verts.length) :
    closedSeg (P.v (P.prev i)) (P.v i) ∩ closedSeg (P.v i) (P.v (P.next i)) = {P.v i} := by
  have h := (P.edges_disjoint (P.prev i) i (P.prev_ne i)).2 (P.next_prev i)
  have hidx : (⟨((P.prev i).val + 1) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ :
      Fin P.verts.length) = i := P.next_prev i
  simpa only [v, next, hidx] using h

/-- Interior CCW angle `θ_P(v_i)` at vertex `i`: from outgoing `v_i → v_{i+1}` CCW to
incoming-reversed `v_i → v_{i-1}`. Always lies strictly in `(0, 2π)`. -/
noncomputable def polyAngle (P : SimplePoly) (i : Fin P.verts.length) : ℝ :=
  ccwAngle (dirVec (P.v i) (P.v (P.next i))) (dirVec (P.v i) (P.v (P.prev i)))

lemma dirVec_next_ne_prev (P : SimplePoly) (i : Fin P.verts.length) :
    dirVec (P.v i) (P.v (P.next i)) ≠ dirVec (P.v i) (P.v (P.prev i)) := by
  intro heq
  set d1 := dist (P.v i) (P.v (P.next i))
  set d2 := dist (P.v i) (P.v (P.prev i))
  have hd1 : 0 < d1 := dist_pos.mpr (P.v_ne_next i)
  have hd2 : 0 < d2 := dist_pos.mpr (P.v_ne_prev i)
  set r := min d1 d2 / 2
  have hr : 0 < r := by positivity
  have hr_le : r ≤ min d1 d2 := by
    have hm : 0 < min d1 d2 := lt_min hd1 hd2
    dsimp only [r]; linarith
  set z := P.v i + r • dirVec (P.v i) (P.v (P.next i))
  have hz1 : z ∈ closedSeg (P.v i) (P.v (P.next i)) := by
    refine ⟨r / d1, by positivity, ?_, ?_⟩
    · rw [div_le_one hd1]; exact le_trans hr_le (min_le_left _ _)
    · have h := dirVec_eq_smul (P.v_ne_next i)
      change z = (1 - r / d1) • P.v i + (r / d1) • P.v (P.next i)
      ext k
      have hk := congrArg (fun p : Plane => p k) h
      simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hk ⊢
      have hd1' : d1 ≠ 0 := ne_of_gt hd1
      field_simp [hd1']
      nlinarith
  have hz2 : z ∈ closedSeg (P.v (P.prev i)) (P.v i) := by
    rw [closedSeg_symm]
    refine ⟨r / d2, by positivity, ?_, ?_⟩
    · rw [div_le_one hd2]; exact le_trans hr_le (min_le_right _ _)
    · have h := dirVec_eq_smul (P.v_ne_prev i)
      change z = (1 - r / d2) • P.v i + (r / d2) • P.v (P.prev i)
      rw [show z = P.v i + r • dirVec (P.v i) (P.v (P.prev i)) by rw [← heq]]
      ext k
      have hk := congrArg (fun p : Plane => p k) h
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hk ⊢
      have hd2' : d2 ≠ 0 := ne_of_gt hd2
      field_simp [hd2']
      nlinarith
  have hmem : z ∈ closedSeg (P.v (P.prev i)) (P.v i) ∩ closedSeg (P.v i) (P.v (P.next i)) :=
    ⟨hz2, hz1⟩
  rw [P.adj_edges_inter i, Set.mem_singleton_iff] at hmem
  have hzero : r • dirVec (P.v i) (P.v (P.next i)) = 0 := by
    have := congrArg (fun p => p - P.v i) hmem
    simpa [z] using this
  have hu0 : dirVec (P.v i) (P.v (P.next i)) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hr)
  have hu1 := dirVec_unit (P.v_ne_next i)
  rw [hu0] at hu1; simp at hu1

lemma polyAngle_mem_Ioo (P : SimplePoly) (i : Fin P.verts.length) :
    0 < P.polyAngle i ∧ P.polyAngle i < 2 * Real.pi :=
  ⟨ccwAngle_pos_of_ne (dirVec_unit (P.v_ne_next i)) (dirVec_unit (P.v_ne_prev i))
    (P.dirVec_next_ne_prev i),
   (ccwAngle_mem_Ico (dirVec_unit (P.v_ne_next i)) (dirVec_unit (P.v_ne_prev i))).2⟩

end SimplePoly

/-! ### Half-Open Horizontal East-Ray Crossing Parity `inPoly` & `vertFlip` Local Constancy -/

/-- Does the closed segment `[a, b]` cross the open East ray `{x + (t, 0) : t > 0}` under the
half-open vertical rule `(x₁ < a₁) ≠ (x₁ < b₁)`? -/
noncomputable def crossesRay (a b x : Plane) : Bool :=
  decide ((x 1 < a 1) ≠ (x 1 < b 1)) &&
  decide (x 0 < a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1))

/-- Exact pointwise symmetry `crossesRay a b x = crossesRay b a x` for ALL `a, b, x : Plane`. -/
lemma crossesRay_symm (a b x : Plane) : crossesRay a b x = crossesRay b a x := by
  unfold crossesRay
  by_cases h1 : (x 1 < a 1) ≠ (x 1 < b 1)
  · have h2 : (x 1 < b 1) ≠ (x 1 < a 1) := Ne.symm h1
    have hne : b 1 - a 1 ≠ 0 := by
      intro h; have : a 1 = b 1 := by linarith
      rw [this] at h1; exact h1 rfl
    have hne' : a 1 - b 1 ≠ 0 := by intro h; apply hne; linarith
    have heq : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) =
               b 0 + (x 1 - b 1) * (a 0 - b 0) / (a 1 - b 1) := by
      field_simp [hne, hne']; ring
    simp [h1, h2, heq]
  · have h2 : ¬ ((x 1 < b 1) ≠ (x 1 < a 1)) := fun h => h1 h.symm
    simp [h1, h2]

/-- Horizontal edges (`a 1 = b 1`) never trigger `crossesRay`. -/
lemma crossesRay_horiz {a b : Plane} (h : a 1 = b 1) (x : Plane) :
    crossesRay a b x = false := by
  simp [crossesRay, h]

/-- Vertex-flip parity term for `x₀ ∉ [a, b]`: captures the exact toggle of `crossesRay`
when moving from `x₀` to a nearby `x ∈ B(x₀, δ)`. -/
noncomputable def vertFlip (x₀ x v : Plane) : Bool :=
  decide (v 1 = x₀ 1 ∧ x₀ 0 < v 0) && decide (x 1 < x₀ 1)

/-- **Core Local Edge-Flip Lemma (All 4 Cases Unified):**
For ANY segment `[a, b]` NOT containing `x₀`, there exists `δ > 0` such that for all `x` with
`dist x x₀ < δ`, the parity flip `xor (crossesRay a b x) (crossesRay a b x₀)` equals
`xor (vertFlip x₀ x a) (vertFlip x₀ x b)`. -/
lemma crossesRay_flip_eq_vertFlip {a b x₀ : Plane} (hnot : x₀ ∉ closedSeg a b) :
    ∃ δ > 0, ∀ x : Plane, dist x x₀ < δ →
      xor (crossesRay a b x) (crossesRay a b x₀) =
      xor (vertFlip x₀ x a) (vertFlip x₀ x b) := by
  -- Helper: dist x x₀ < δ implies |x 0 - x₀ 0| < δ and |x 1 - x₀ 1| < δ
  have coord_bound : ∀ {x : Plane} {δ : ℝ}, dist x x₀ < δ →
      |x 0 - x₀ 0| < δ ∧ |x 1 - x₀ 1| < δ := by
    intro x δ hd
    have hsq := plane_dist_sq x x₀
    have h0 : (x 0 - x₀ 0) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg (x 1 - x₀ 1), dist_nonneg (x := x) (y := x₀)]
    have h1 : (x 1 - x₀ 1) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg (x 0 - x₀ 0), dist_nonneg (x := x) (y := x₀)]
    have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hd
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  -- Case 1: Horizontal edge a 1 = b 1
  by_cases hhor : a 1 = b 1
  · refine ⟨1, zero_lt_one, fun x _ => ?_⟩
    rw [crossesRay_horiz hhor x, crossesRay_horiz hhor x₀, Bool.xor_self]
    by_cases hy : a 1 = x₀ 1
    · -- Since x₀ ∉ [a, b] and a 1 = b 1 = x₀ 1, a 0 and b 0 lie on the SAME side of x₀ 0
      have hsame : (x₀ 0 < a 0) ↔ (x₀ 0 < b 0) := by
        have hnot_between : ∀ u v : Plane, u 1 = x₀ 1 → v 1 = x₀ 1 → x₀ ∉ closedSeg u v →
            ¬ (u 0 ≤ x₀ 0 ∧ x₀ 0 ≤ v 0) := by
          intro u v hu hv hns ⟨h1, h2⟩
          by_cases huv : u 0 = v 0
          · apply hns
            refine ⟨0, le_rfl, zero_le_one, ?_⟩
            ext i; fin_cases i
            · change x₀ 0 = ((1 - (0 : ℝ)) • u + (0 : ℝ) • v) 0; simp; linarith
            · change x₀ 1 = ((1 - (0 : ℝ)) • u + (0 : ℝ) • v) 1; simp; linarith
          · have hlt : u 0 < v 0 := lt_of_le_of_ne (le_trans h1 h2) huv
            apply hns
            refine ⟨(x₀ 0 - u 0) / (v 0 - u 0), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), ?_⟩
            ext i; fin_cases i
            · change x₀ 0 = ((1 - (x₀ 0 - u 0) / (v 0 - u 0)) • u + ((x₀ 0 - u 0) / (v 0 - u 0)) • v) 0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
            · change x₀ 1 = ((1 - (x₀ 0 - u 0) / (v 0 - u 0)) • u + ((x₀ 0 - u 0) / (v 0 - u 0)) • v) 1
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, hv]
              ring
        have h1 := hnot_between a b hy (by linarith) hnot
        have h2 := hnot_between b a (by linarith) hy (by rwa [closedSeg_symm])
        constructor <;> intro h <;> by_contra h' <;> push Not at h'
        · exact h2 ⟨h', le_of_lt h⟩
        · exact h1 ⟨h', le_of_lt h⟩
      have hv_eq : vertFlip x₀ x a = vertFlip x₀ x b := by
        unfold vertFlip; simp [hy, hhor.symm.trans hy, hsame]
      rw [hv_eq, Bool.xor_self]
    · have hb : b 1 ≠ x₀ 1 := fun h => hy (hhor.trans h)
      simp [vertFlip, hy, hb]
  -- Case 2: Non-horizontal edge a 1 ≠ b 1
  -- Define linear x-intercept function L(y) = a 0 + (y - a 1) * (b 0 - a 0) / (b 1 - a 1)
  set L : ℝ → ℝ := fun y => a 0 + (y - a 1) * (b 0 - a 0) / (b 1 - a 1)
  have hL_cont : Continuous L := by fun_prop
  -- Helper for endpoint y-match: when u 1 = x₀ 1 and v 1 ≠ x₀ 1
  have endpoint_case : ∀ {u v : Plane}, u 1 ≠ v 1 → u 1 = x₀ 1 → x₀ ∉ closedSeg u v →
      ∃ δ > 0, ∀ x : Plane, dist x x₀ < δ →
        xor (crossesRay u v x) (crossesRay u v x₀) =
        xor (vertFlip x₀ x u) (vertFlip x₀ x v) := by
    intro u v huv huy hns
    have hvy : v 1 ≠ x₀ 1 := by intro h; apply huv; linarith
    have hux : u 0 ≠ x₀ 0 := by
      intro hx; apply hns
      refine ⟨0, le_rfl, zero_le_one, ?_⟩
      ext i; fin_cases i
      · change x₀ 0 = ((1 - (0 : ℝ)) • u + (0 : ℝ) • v) 0; simp [hx]
      · change x₀ 1 = ((1 - (0 : ℝ)) • u + (0 : ℝ) • v) 1; simp [huy]
    set Lu : ℝ → ℝ := fun y => u 0 + (y - u 1) * (v 0 - u 0) / (v 1 - u 1)
    have hLu0 : Lu (x₀ 1) = u 0 := by simp [Lu, huy]
    set slope := |(v 0 - u 0) / (v 1 - u 1)| + 1
    have hslope : 0 < slope := by positivity
    set δ := min (|v 1 - x₀ 1| / 2) (|u 0 - x₀ 0| / (2 * slope))
    have hδ : 0 < δ := lt_min (by positivity [abs_pos.mpr (sub_ne_zero.mpr hvy)])
      (by positivity [abs_pos.mpr (sub_ne_zero.mpr hux)])
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨hx0, hx1⟩ := coord_bound hx
    have hx0_lt : |x 0 - x₀ 0| < |u 0 - x₀ 0| / 2 := by
      have h1 : |x 0 - x₀ 0| < |u 0 - x₀ 0| / (2 * slope) := lt_of_lt_of_le hx0 (min_le_right _ _)
      have h2 : |u 0 - x₀ 0| / (2 * slope) ≤ |u 0 - x₀ 0| / 2 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        have : (1 : ℝ) ≤ slope := by linarith [abs_nonneg ((v 0 - u 0) / (v 1 - u 1))]
        linarith
      linarith
    have hLu_diff : |Lu (x 1) - u 0| < |u 0 - x₀ 0| / 2 := by
      have hsub : Lu (x 1) - u 0 = (x 1 - x₀ 1) * ((v 0 - u 0) / (v 1 - u 1)) := by
        simp only [Lu, huy]; ring
      rw [hsub, abs_mul]
      have h1 : |x 1 - x₀ 1| < |u 0 - x₀ 0| / (2 * slope) := lt_of_lt_of_le hx1 (min_le_right _ _)
      have h2 : |(v 0 - u 0) / (v 1 - u 1)| < slope := by linarith
      have h3 : |x 1 - x₀ 1| * |(v 0 - u 0) / (v 1 - u 1)| ≤
          (|u 0 - x₀ 0| / (2 * slope)) * slope := by
        apply mul_le_mul (le_of_lt h1) (le_of_lt h2) (abs_nonneg _) (by positivity)
      have h4 : (|u 0 - x₀ 0| / (2 * slope)) * slope = |u 0 - x₀ 0| / 2 := by
        field_simp [ne_of_gt hslope]
      have h5 : |x 1 - x₀ 1| * |(v 0 - u 0) / (v 1 - u 1)| < (|u 0 - x₀ 0| / (2 * slope)) * slope := by
        nlinarith [abs_nonneg (x 1 - x₀ 1), abs_nonneg ((v 0 - u 0) / (v 1 - u 1)),
          abs_pos.mpr (sub_ne_zero.mpr hux), h1, h2]
      linarith
    have hvy_same : (x 1 < v 1) ↔ (x₀ 1 < v 1) := by
      have h1 : |x 1 - x₀ 1| < |v 1 - x₀ 1| / 2 := lt_of_lt_of_le hx1 (min_le_left _ _)
      rcases lt_or_gt_of_ne hvy with hv_lt | hv_gt
      · have habs : |v 1 - x₀ 1| = x₀ 1 - v 1 := by rw [abs_of_neg (by linarith)]; ring
        rw [habs] at h1
        have hlt1 : ¬ (x 1 < v 1) := by linarith [(abs_lt.mp h1).1]
        have hlt2 : ¬ (x₀ 1 < v 1) := by linarith
        simp [hlt1, hlt2]
      · have habs : |v 1 - x₀ 1| = v 1 - x₀ 1 := abs_of_pos (by linarith)
        rw [habs] at h1
        have hlt1 : x 1 < v 1 := by linarith [(abs_lt.mp h1).2]
        have hlt2 : x₀ 1 < v 1 := hv_gt
        simp [hlt1, hlt2]
    rcases lt_or_gt_of_ne hux with hu_lt | hu_gt
    · -- u 0 < x₀ 0: both crossesRay are false and both vertFlip are false
      have habs : |u 0 - x₀ 0| = x₀ 0 - u 0 := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hx0_lt hLu_diff
      have hnot_x : ¬ (x 0 < Lu (x 1)) := by
        linarith [(abs_lt.mp hx0_lt).1, (abs_lt.mp hLu_diff).2]
      have hnot_x0 : ¬ (x₀ 0 < Lu (x₀ 1)) := by rw [hLu0]; linarith
      have hc1 : crossesRay u v x = false := by
        unfold crossesRay
        have : ¬ (x 0 < u 0 + (x 1 - u 1) * (v 0 - u 0) / (v 1 - u 1)) := hnot_x
        simp [this]
      have hc0 : crossesRay u v x₀ = false := by
        unfold crossesRay
        have : ¬ (x₀ 0 < u 0 + (x₀ 1 - u 1) * (v 0 - u 0) / (v 1 - u 1)) := hnot_x0
        simp [this]
      have hf1 : vertFlip x₀ x u = false := by
        unfold vertFlip; simp [show ¬ (x₀ 0 < u 0) by linarith]
      have hf2 : vertFlip x₀ x v = false := by unfold vertFlip; simp [hvy]
      rw [hc1, hc0, hf1, hf2]
    · -- x₀ 0 < u 0: both x 0 < Lu (x 1) and x₀ 0 < Lu (x₀ 1) are true!
      have habs : |u 0 - x₀ 0| = u 0 - x₀ 0 := abs_of_pos (by linarith)
      rw [habs] at hx0_lt hLu_diff
      have hyes_x : x 0 < Lu (x 1) := by
        linarith [(abs_lt.mp hx0_lt).2, (abs_lt.mp hLu_diff).1]
      have hyes_x0 : x₀ 0 < Lu (x₀ 1) := by rw [hLu0]; exact hu_gt
      have hc1 : crossesRay u v x = decide ((x 1 < x₀ 1) ≠ (x₀ 1 < v 1)) := by
        unfold crossesRay
        change (decide ((x 1 < u 1) ≠ (x 1 < v 1)) && decide (x 0 < Lu (x 1))) = _
        simp [hyes_x, huy, hvy_same]
      have hc0 : crossesRay u v x₀ = decide (x₀ 1 < v 1) := by
        unfold crossesRay
        change (decide ((x₀ 1 < u 1) ≠ (x₀ 1 < v 1)) && decide (x₀ 0 < Lu (x₀ 1))) = _
        simp [hyes_x0, huy]
      have hf1 : vertFlip x₀ x u = decide (x 1 < x₀ 1) := by
        unfold vertFlip; simp [huy, hu_gt]
      have hf2 : vertFlip x₀ x v = false := by unfold vertFlip; simp [hvy]
      rw [hc1, hc0, hf1, hf2]
      by_cases hp : x 1 < x₀ 1 <;> by_cases hq : x₀ 1 < v 1 <;> simp [hp, hq]
  by_cases ha : a 1 = x₀ 1
  · exact endpoint_case hhor ha hnot
  by_cases hb : b 1 = x₀ 1
  · obtain ⟨δ, hδ, h⟩ := endpoint_case (Ne.symm hhor) hb (by rwa [closedSeg_symm])
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [crossesRay_symm a b x, crossesRay_symm a b x₀, Bool.xor_comm (vertFlip x₀ x a)]
    exact h x hx
  -- Case 3: Neither endpoint has y = x₀ 1 (so both vertFlips are false, crossesRay is locally constant!)
  have hfa : ∀ x, vertFlip x₀ x a = false := fun x => by unfold vertFlip; simp [ha]
  have hfb : ∀ x, vertFlip x₀ x b = false := fun x => by unfold vertFlip; simp [hb]
  by_cases hcross_y : (x₀ 1 < a 1) ≠ (x₀ 1 < b 1)
  · -- x₀ 1 is strictly between a 1 and b 1; hence x₀ 0 ≠ L (x₀ 1) since x₀ ∉ [a, b]
    have hx_ne_L : x₀ 0 ≠ L (x₀ 1) := by
      intro heq; apply hnot
      set t := (x₀ 1 - a 1) / (b 1 - a 1)
      have ht01 : 0 ≤ t ∧ t ≤ 1 := by
        rcases lt_or_gt_of_ne hhor with hlt | hgt
        · have h1 : a 1 < x₀ 1 := by
            by_contra h; push Not at h
            have ha' : x₀ 1 < a 1 := lt_of_le_of_ne h (Ne.symm ha)
            have hb' : x₀ 1 < b 1 := lt_trans ha' hlt
            exact hcross_y (by simp [ha', hb'])
          have h2 : x₀ 1 < b 1 := by
            by_contra h; push Not at h
            have hb' : b 1 < x₀ 1 := lt_of_le_of_ne h hb
            exact hcross_y (by simp [show ¬ (x₀ 1 < a 1) by linarith, show ¬ (x₀ 1 < b 1) by linarith])
          exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        · have h1 : b 1 < x₀ 1 := by
            by_contra h; push Not at h
            have hb' : x₀ 1 < b 1 := lt_of_le_of_ne h (Ne.symm hb)
            have ha' : x₀ 1 < a 1 := lt_trans hb' hgt
            exact hcross_y (by simp [ha', hb'])
          have h2 : x₀ 1 < a 1 := by
            by_contra h; push Not at h
            have ha' : a 1 < x₀ 1 := lt_of_le_of_ne h ha
            exact hcross_y (by simp [show ¬ (x₀ 1 < a 1) by linarith, show ¬ (x₀ 1 < b 1) by linarith])
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
      refine ⟨t, ht01.1, ht01.2, ?_⟩
      ext i; fin_cases i
      · change x₀ 0 = ((1 - t) • a + t • b) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        rw [heq]; simp only [L]; field_simp [sub_ne_zero.mpr (Ne.symm hhor)]; ring
      · change x₀ 1 = ((1 - t) • a + t • b) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [sub_ne_zero.mpr (Ne.symm hhor)]; ring
    set slope := |(b 0 - a 0) / (b 1 - a 1)| + 1
    have hslope : 0 < slope := by positivity
    set δ := min (min (|a 1 - x₀ 1| / 2) (|b 1 - x₀ 1| / 2)) (|L (x₀ 1) - x₀ 0| / (2 * slope))
    have hδ : 0 < δ := lt_min
      (lt_min (by positivity [abs_pos.mpr (sub_ne_zero.mpr ha)])
              (by positivity [abs_pos.mpr (sub_ne_zero.mpr hb)]))
      (by positivity [abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx_ne_L))])
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨hx0, hx1⟩ := coord_bound hx
    have hsame_side : ∀ {y : ℝ}, y ≠ x₀ 1 → |x 1 - x₀ 1| < |y - x₀ 1| / 2 →
        ((x 1 < y) ↔ (x₀ 1 < y)) := by
      intro y hy hlt
      rcases lt_or_gt_of_ne hy with h1 | h2
      · have habs : |y - x₀ 1| = x₀ 1 - y := by rw [abs_of_neg (by linarith)]; ring
        rw [habs] at hlt
        simp [show ¬ (x 1 < y) by linarith [(abs_lt.mp hlt).1], show ¬ (x₀ 1 < y) by linarith]
      · have habs : |y - x₀ 1| = y - x₀ 1 := abs_of_pos (by linarith)
        rw [habs] at hlt
        simp [show x 1 < y by linarith [(abs_lt.mp hlt).2], h2]
    have ha_s := hsame_side ha (lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hb_s := hsame_side hb (lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hx0_lt : |x 0 - x₀ 0| < |L (x₀ 1) - x₀ 0| / 2 := by
      have h1 : |x 0 - x₀ 0| < |L (x₀ 1) - x₀ 0| / (2 * slope) := lt_of_lt_of_le hx0 (min_le_right _ _)
      have h2 : |L (x₀ 1) - x₀ 0| / (2 * slope) ≤ |L (x₀ 1) - x₀ 0| / 2 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        linarith [abs_nonneg ((b 0 - a 0) / (b 1 - a 1))]
      linarith
    have hL_diff : |L (x 1) - L (x₀ 1)| < |L (x₀ 1) - x₀ 0| / 2 := by
      have hsub : L (x 1) - L (x₀ 1) = (x 1 - x₀ 1) * ((b 0 - a 0) / (b 1 - a 1)) := by
        simp only [L]; ring
      rw [hsub, abs_mul]
      have h1 : |x 1 - x₀ 1| < |L (x₀ 1) - x₀ 0| / (2 * slope) := lt_of_lt_of_le hx1 (min_le_right _ _)
      have h2 : |(b 0 - a 0) / (b 1 - a 1)| < slope := by linarith
      have h4 : (|L (x₀ 1) - x₀ 0| / (2 * slope)) * slope = |L (x₀ 1) - x₀ 0| / 2 := by
        field_simp [ne_of_gt hslope]
      have h5 : |x 1 - x₀ 1| * |(b 0 - a 0) / (b 1 - a 1)| < (|L (x₀ 1) - x₀ 0| / (2 * slope)) * slope := by
        nlinarith [abs_nonneg (x 1 - x₀ 1), abs_nonneg ((b 0 - a 0) / (b 1 - a 1)),
          abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx_ne_L)), h1, h2]
      linarith
    have hLx_same : (x 0 < L (x 1)) ↔ (x₀ 0 < L (x₀ 1)) := by
      rcases lt_or_gt_of_ne hx_ne_L with h1 | h2
      · have habs : |L (x₀ 1) - x₀ 0| = L (x₀ 1) - x₀ 0 := abs_of_pos (by linarith)
        rw [habs] at hx0_lt hL_diff
        simp [show x 0 < L (x 1) by linarith [(abs_lt.mp hx0_lt).2, (abs_lt.mp hL_diff).1], h1]
      · have habs : |L (x₀ 1) - x₀ 0| = x₀ 0 - L (x₀ 1) := by rw [abs_of_neg (by linarith)]; ring
        rw [habs] at hx0_lt hL_diff
        simp [show ¬ (x 0 < L (x 1)) by linarith [(abs_lt.mp hx0_lt).1, (abs_lt.mp hL_diff).2],
          show ¬ (x₀ 0 < L (x₀ 1)) by linarith]
    have hcr : crossesRay a b x = crossesRay a b x₀ := by
      unfold crossesRay
      change (decide ((x 1 < a 1) ≠ (x 1 < b 1)) && decide (x 0 < L (x 1))) =
             (decide ((x₀ 1 < a 1) ≠ (x₀ 1 < b 1)) && decide (x₀ 0 < L (x₀ 1)))
      simp [ha_s, hb_s, hLx_same]
    rw [hcr, hfa, hfb, Bool.xor_self, Bool.xor_self]
  · -- x₀ 1 is strictly outside the y-interval of [a, b]: crossesRay is constantly false near x₀!
    set δ := min (|a 1 - x₀ 1| / 2) (|b 1 - x₀ 1| / 2)
    have hδ : 0 < δ := lt_min (by positivity [abs_pos.mpr (sub_ne_zero.mpr ha)])
                              (by positivity [abs_pos.mpr (sub_ne_zero.mpr hb)])
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨_, hx1⟩ := coord_bound hx
    have hsame_side : ∀ {y : ℝ}, y ≠ x₀ 1 → |x 1 - x₀ 1| < |y - x₀ 1| / 2 →
        ((x 1 < y) ↔ (x₀ 1 < y)) := by
      intro y hy hlt
      rcases lt_or_gt_of_ne hy with h1 | h2
      · have habs : |y - x₀ 1| = x₀ 1 - y := by rw [abs_of_neg (by linarith)]; ring
        rw [habs] at hlt
        simp [show ¬ (x 1 < y) by linarith [(abs_lt.mp hlt).1], show ¬ (x₀ 1 < y) by linarith]
      · have habs : |y - x₀ 1| = y - x₀ 1 := abs_of_pos (by linarith)
        rw [habs] at hlt
        simp [show x 1 < y by linarith [(abs_lt.mp hlt).2], h2]
    have ha_s := hsame_side ha (lt_of_lt_of_le hx1 (min_le_left _ _))
    have hb_s := hsame_side hb (lt_of_lt_of_le hx1 (min_le_right _ _))
    have hcr : crossesRay a b x = crossesRay a b x₀ := by
      unfold crossesRay
      simp [ha_s, hb_s, hcross_y]
    rw [hcr, hfa, hfb, Bool.xor_self, Bool.xor_self]

/-- Exact zero-trig polygonal Jordan parity: XOR of `crossesRay` across all edges of `P`. -/
noncomputable def inPoly (P : SimplePoly) (x : Plane) : Bool :=
  (List.finRange P.verts.length).foldl
    (fun acc i => xor acc (crossesRay (P.v i) (P.v (P.next i)) x)) false

lemma foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc a => xor acc (f a)) b = xor b (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (f hd)), ih (f hd), Bool.xor_assoc]

lemma foldl_xor_xor {α : Type*} (l : List α) (f g : α → Bool) :
    xor (l.foldl (fun acc a => xor acc (f a)) false)
        (l.foldl (fun acc a => xor acc (g a)) false) =
    l.foldl (fun acc a => xor acc (xor (f a) (g a))) false := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init tl f (f hd), foldl_xor_init tl g (g hd),
      foldl_xor_init tl (fun a => xor (f a) (g a)) (xor (f hd) (g hd))]
    rw [← ih]
    cases f hd <;> cases g hd <;>
      cases tl.foldl (fun acc a => xor acc (f a)) false <;>
      cases tl.foldl (fun acc a => xor acc (g a)) false <;> rfl

lemma foldl_xor_congr {α : Type*} (l : List α) (f g : α → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.foldl (fun acc a => xor acc (f a)) false = l.foldl (fun acc a => xor acc (g a)) false := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init tl f, foldl_xor_init tl g,
      h hd (by simp), ih (fun a ha => h a (by simp [ha]))]

/-- Telescoping cancellation: XOR of `xor (f i) (f (P.next i))` over `List.finRange m` is `false`! -/
lemma foldl_xor_cycle_cancel (P : SimplePoly) (f : Fin P.verts.length → Bool) :
    (List.finRange P.verts.length).foldl
      (fun acc i => xor acc (xor (f i) (f (P.next i)))) false = false := by
  have h1 : ∀ (k : ℕ) (hk : k ≤ P.verts.length),
      ((List.finRange P.verts.length).take k).foldl
        (fun acc i => xor acc (xor (f i) (f (P.next i)))) false =
      if h0 : k = 0 then false
      else xor (f ⟨0, by have := P.len_ge; omega⟩)
               (f (P.next ⟨k - 1, by omega⟩)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have hr : r < P.verts.length := by omega
      have htake : (List.finRange P.verts.length).take (r + 1) =
          (List.finRange P.verts.length).take r ++ [⟨r, hr⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr])]
        simp
      rw [htake, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have hnext_eq : P.next ⟨r - 1, by omega⟩ = ⟨r, hr⟩ := by
          ext; simp only [SimplePoly.next]
          rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
        rw [hnext_eq]
        cases f ⟨0, by have := P.len_ge; omega⟩ <;> cases f ⟨r, hr⟩ <;>
          cases f (P.next ⟨r, hr⟩) <;> rfl
  have hfull := h1 P.verts.length le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull]
  have hm0 : P.verts.length ≠ 0 := by have := P.len_ge; omega
  simp only [hm0, ↓reduceDIte]
  have hwrap : P.next ⟨P.verts.length - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [SimplePoly.next]
    rw [show P.verts.length - 1 + 1 = P.verts.length by omega, Nat.mod_self]
  rw [hwrap, Bool.xor_self]

/-- **Local Constancy of `inPoly P` on `(P.boundary)ᶜ`:**
Every point `x₀ ∉ P.boundary` has an open ball `B(x₀, δ)` on which `inPoly P` is constant! -/
theorem inPoly_locally_constant (P : SimplePoly) {x₀ : Plane} (hnot : x₀ ∉ P.boundary) :
    ∃ δ > 0, ∀ x : Plane, dist x x₀ < δ → inPoly P x = inPoly P x₀ := by
  have hper : ∀ i : Fin P.verts.length, ∃ δ > 0, ∀ x : Plane, dist x x₀ < δ →
      xor (crossesRay (P.v i) (P.v (P.next i)) x) (crossesRay (P.v i) (P.v (P.next i)) x₀) =
      xor (vertFlip x₀ x (P.v i)) (vertFlip x₀ x (P.v (P.next i))) := by
    intro i
    apply crossesRay_flip_eq_vertFlip
    intro hmem; exact hnot (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  choose δf hδpos hδspec using hper
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty :=
    ⟨⟨0, by have := P.len_ge; omega⟩, Finset.mem_univ _⟩
  set δ := (Finset.univ.image δf).min' (hne.image δf)
  have hδ : 0 < δ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image δf))
    change 0 < (Finset.univ.image δf).min' (hne.image δf)
    rw [← hi]; exact hδpos i
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hxor : xor (inPoly P x) (inPoly P x₀) = false := by
    unfold inPoly
    rw [foldl_xor_xor]
    rw [foldl_xor_congr _ _ (fun i => xor (vertFlip x₀ x (P.v i)) (vertFlip x₀ x (P.v (P.next i))))]
    · exact foldl_xor_cycle_cancel P (fun i => vertFlip x₀ x (P.v i))
    · intro i _
      exact hδspec i x (lt_of_lt_of_le hx (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  cases h1 : inPoly P x <;> cases h2 : inPoly P x₀ <;> simp_all

/-- **Continuous / Connected Invariance of `inPoly P`:**
If `S ⊆ (P.boundary)ᶜ` is preconnected (e.g. a closed segment, open ball, or polygonal path),
then `inPoly P` is constant on `S`! -/
theorem inPoly_eq_of_isPreconnected (P : SimplePoly) {S : Set Plane}
    (hconn : IsPreconnected S) (hdisj : Disjoint S P.boundary)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) :
    inPoly P p = inPoly P q := by
  have hcont : ContinuousOn (inPoly P) S := by
    intro x hx
    have hnot : x ∉ P.boundary := Set.disjoint_left.mp hdisj hx
    obtain ⟨δ, hδ, hconst⟩ := inPoly_locally_constant P hnot
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_eventually_nhds
        (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => (hconst y hy).symm⟩))
  have hpre : IsPreconnected (inPoly P '' S) := hconn.image (inPoly P) hcont
  by_contra hne
  have hcov : inPoly P '' S ⊆ ({true} : Set Bool) ∪ ({false} : Set Bool) := by
    intro b _; cases b <;> simp
  have hdisj_tf : Disjoint ({true} : Set Bool) {false} := by simp
  have h1 : (inPoly P '' S ∩ {true}).Nonempty := by
    cases hp' : inPoly P p
    · have hq' : inPoly P q = true := by cases h : inPoly P q <;> simp_all
      exact ⟨true, ⟨q, hq, hq'⟩, rfl⟩
    · exact ⟨true, ⟨p, hp, hp'⟩, rfl⟩
  have h2 : (inPoly P '' S ∩ {false}).Nonempty := by
    cases hp' : inPoly P p
    · exact ⟨false, ⟨p, hp, hp'⟩, rfl⟩
    · have hq' : inPoly P q = false := by cases h : inPoly P q <;> simp_all
      exact ⟨false, ⟨q, hq, hq'⟩, rfl⟩
  have hinter := hpre {true} {false} (isOpen_discrete _) (isOpen_discrete _) hcov h1 h2
  obtain ⟨b, _, hb1, hb2⟩ := hinter
  simp only [Set.mem_singleton_iff] at hb1 hb2
  exact Bool.noConfusion (hb1.symm.trans hb2)

/-- **Segment Invariance of `inPoly P`:**
If `[p, q] ∩ P.boundary = ∅`, then `inPoly P p = inPoly P q`. -/
theorem inPoly_segment_inv (P : SimplePoly) {p q : Plane}
    (hdisj : Disjoint (closedSeg p q) P.boundary) :
    inPoly P p = inPoly P q := by
  have hconn : IsPreconnected (closedSeg p q) := by
    have himg : closedSeg p q = (fun t : ℝ => (1 - t) • p + t • q) '' Set.Icc 0 1 := by
      ext z; simp only [closedSeg, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨t, ht0, ht1, rfl⟩
    rw [himg]
    exact isPreconnected_Icc.image _ (by fun_prop)
  exact inPoly_eq_of_isPreconnected P hconn hdisj (left_mem_closedSeg p q) (right_mem_closedSeg p q)

/-- Any point strictly East of all vertices of `P` has `inPoly P x = false`. -/
lemma inPoly_far_east (P : SimplePoly) {x : Plane}
    (heast : ∀ i : Fin P.verts.length, P.v i 0 < x 0) :
    inPoly P x = false := by
  unfold inPoly
  have hall : ∀ i ∈ List.finRange P.verts.length,
      crossesRay (P.v i) (P.v (P.next i)) x = false := by
    intro i _
    unfold crossesRay
    by_cases h1 : (x 1 < P.v i 1) ≠ (x 1 < P.v (P.next i) 1)
    · have ha := heast i
      have hb := heast (P.next i)
      -- Since x 1 lies strictly between a 1 and b 1, convex combination lies ≤ max(a 0, b 0) < x 0!
      set a := P.v i; set b := P.v (P.next i)
      have hne : b 1 - a 1 ≠ 0 := by
        intro h; have : a 1 = b 1 := by linarith
        rw [this] at h1; exact h1 rfl
      set t := (x 1 - a 1) / (b 1 - a 1)
      have ht01 : 0 ≤ t ∧ t ≤ 1 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mp hne) with hlt | hgt
        · -- b 1 < a 1
          have hlo : b 1 ≤ x 1 := by
            by_contra h; push Not at h
            exact h1 (by simp [lt_trans h hlt, h])
          have hhi : x 1 < a 1 := by
            by_contra h; push Not at h
            exact h1 (by simp [h, show ¬ (x 1 < b 1) by linarith])
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
        · -- a 1 < b 1
          have hlo : a 1 ≤ x 1 := by
            by_contra h; push Not at h
            exact h1 (by simp [h, lt_trans h hgt])
          have hhi : x 1 < b 1 := by
            by_contra h; push Not at h
            exact h1 (by simp [show ¬ (x 1 < a 1) by linarith, h])
          exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩
      have hcomb : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = (1 - t) * a 0 + t * b 0 := by
        simp only [t]; field_simp [hne]; ring
      have hlt_x : (1 - t) * a 0 + t * b 0 < x 0 := by
        rcases eq_or_lt_of_le ht01.1 with ht0 | htp
        · rw [← ht0]; linarith
        · nlinarith [ht01.2]
      have hnot_lt : ¬ (x 0 < (1 - t) * a 0 + t * b 0) := by linarith
      simp [hcomb, hnot_lt]
    · simp [h1]
  rw [foldl_xor_congr _ _ (fun _ => false) hall]
  have : ∀ (l : List (Fin P.verts.length)), l.foldl (fun acc _ => xor acc false) false = false := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih => exact ih
  exact this _

/-- Any point strictly West of all vertices of `P` also has `inPoly P x = false`
(via a 3-segment box detour above `max_y` to the far-East half-plane). -/
lemma inPoly_far_west (P : SimplePoly) {x : Plane}
    (hwest : ∀ i : Fin P.verts.length, x 0 < P.v i 0) :
    inPoly P x = false := by
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty :=
    ⟨⟨0, by have := P.len_ge; omega⟩, Finset.mem_univ _⟩
  let xs : Finset ℝ := Finset.univ.image (fun i => P.v i 0)
  let ys : Finset ℝ := Finset.univ.image (fun i => P.v i 1)
  set Mx := xs.max' (hne.image _) + 1
  set My := max (x 1) (ys.max' (hne.image _)) + 1
  have hMx : ∀ i, P.v i 0 < Mx := fun i =>
    lt_of_le_of_lt (Finset.le_max' xs (P.v i 0) (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by linarith)
  have hMy : ∀ i, P.v i 1 < My := fun i =>
    lt_of_le_of_lt (le_trans (Finset.le_max' ys (P.v i 1) (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (le_max_right _ _)) (by linarith)
  set p1 : Plane := !₂[x 0, My]
  set p2 : Plane := !₂[Mx, My]
  have hd1 : Disjoint (closedSeg x p1) P.boundary := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht0, ht1, rfl⟩ hz
    obtain ⟨i, s, hs0, hs1, hze⟩ := Set.mem_iUnion.mp hz
    have hzx : ((1 - t) • x + t • p1) 0 = x 0 := by simp [p1]; ring
    have hze0 := congrArg (fun q : Plane => q 0) hze
    rw [hzx] at hze0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hze0
    have hlt1 := hwest i; have hlt2 := hwest (P.next i)
    rcases eq_or_lt_of_le hs0 with rfl | hsp <;> nlinarith
  have hd2 : Disjoint (closedSeg p1 p2) P.boundary := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht0, ht1, rfl⟩ hz
    obtain ⟨i, s, hs0, hs1, hze⟩ := Set.mem_iUnion.mp hz
    have hzy : ((1 - t) • p1 + t • p2) 1 = My := by simp [p1, p2]; ring
    have hze1 := congrArg (fun q : Plane => q 1) hze
    rw [hzy] at hze1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hze1
    have hlt1 := hMy i; have hlt2 := hMy (P.next i)
    rcases eq_or_lt_of_le hs0 with rfl | hsp <;> nlinarith
  rw [inPoly_segment_inv P hd1, inPoly_segment_inv P hd2]
  exact inPoly_far_east P (fun i => by simpa [p2] using hMx i)

/-! ## Section 3: Local Sector Constancy, Left/Right Side Parity, and Lex-Min Orientation -/

/-- Helper: if `x ∈ closedSeg a b` and `x ≠ a` and `a ≠ b`, then `dirVec a x = dirVec a b`. -/
lemma dirVec_of_mem_closedSeg {a b x : Plane} (hmem : x ∈ closedSeg a b) (hne : x ≠ a) (hab : a ≠ b) :
    dirVec a x = dirVec a b := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hmem
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | hp
    · exfalso; apply hne; simp
    · exact hp
  have hsub : ((1 - t) • a + t • b) - a = t • (b - a) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdist : dist a ((1 - t) • a + t • b) = t * dist a b := by
    rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos),
      ← dist_eq_norm, dist_comm]
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  ext i
  simp only [dirVec, hsub, hdist, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt ht_pos, ne_of_gt hd_pos]

/-- Helper: unit vector at polar angle `α`: `(!₂[cos α, sin α])`. -/
noncomputable def polarVec (α : ℝ) : Plane := !₂[Real.cos α, Real.sin α]

lemma polarVec_unit (α : ℝ) : polarVec α 0 ^ 2 + polarVec α 1 ^ 2 = 1 := by
  simp only [polarVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Real.cos_sq_add_sin_sq α

lemma dist_add_smul_unit (p u : Plane) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r) :
    dist (p + r • u) p = r := by
  have hsq : dist (p + r • u) p ^ 2 = r ^ 2 := by
    rw [plane_dist_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu]
  nlinarith [dist_nonneg (x := p + r • u) (y := p)]

lemma dirVec_add_smul_unit (p u : Plane) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {r : ℝ} (hr : 0 < r) :
    dirVec p (p + r • u) = u := by
  have hd : dist p (p + r • u) = r := by
    rw [dist_comm]; exact dist_add_smul_unit p u hu (le_of_lt hr)
  ext i
  simp only [dirVec, hd, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [ne_of_gt hr]; ring

lemma ccwAngle_polarVec_of_Ioo {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {δ : ℝ}
    (h0 : 0 ≤ δ) (h2 : δ < 2 * Real.pi) :
    ccwAngle u (polarVec (unitAngle u + δ)) = δ := by
  have hub := unitAngle_mem_Ico hu
  have hpv := polarVec_unit (unitAngle u + δ)
  have hcos : Real.cos (unitAngle (polarVec (unitAngle u + δ))) = Real.cos (unitAngle u + δ) := by
    rw [cos_unitAngle hpv]; simp [polarVec]
  have hsin : Real.sin (unitAngle (polarVec (unitAngle u + δ))) = Real.sin (unitAngle u + δ) := by
    rw [sin_unitAngle hpv]; simp [polarVec]
  have hpv_b := unitAngle_mem_Ico hpv
  set θ := unitAngle (polarVec (unitAngle u + δ))
  have hmod : θ = unitAngle u + δ ∨ θ = unitAngle u + δ - 2 * Real.pi := by
    have hdiff_cos : Real.cos (θ - (unitAngle u + δ)) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      nlinarith [Real.cos_sq_add_sin_sq (unitAngle u + δ)]
    by_cases hlt : unitAngle u + δ < 2 * Real.pi
    · left
      have h1 : |θ - (unitAngle u + δ)| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith
      by_contra hne
      have hpos : 0 < |θ - (unitAngle u + δ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hcos_abs : Real.cos |θ - (unitAngle u + δ)| = 1 := by
        rcases le_or_gt 0 (θ - (unitAngle u + δ)) with hp | hn
        · rwa [abs_of_nonneg hp]
        · rw [abs_of_neg hn, Real.cos_neg]; exact hdiff_cos
      rcases le_or_gt |θ - (unitAngle u + δ)| Real.pi with hle | hgt
      · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_of_lt hpos, hle⟩ hpos
        rw [Real.cos_zero] at this; linarith
      · have h2 : 0 < 2 * Real.pi - |θ - (unitAngle u + δ)| := by linarith
        have h3 : 2 * Real.pi - |θ - (unitAngle u + δ)| ≤ Real.pi := by linarith
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_of_lt h2, h3⟩ h2
        rw [Real.cos_zero, Real.cos_two_pi_sub] at this; linarith
    · right
      push Not at hlt
      have h1 : |θ - (unitAngle u + δ - 2 * Real.pi)| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith
      have hdiff2 : Real.cos (θ - (unitAngle u + δ - 2 * Real.pi)) = 1 := by
        rw [show θ - (unitAngle u + δ - 2 * Real.pi) = (θ - (unitAngle u + δ)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]; exact hdiff_cos
      by_contra hne
      have hpos : 0 < |θ - (unitAngle u + δ - 2 * Real.pi)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hcos_abs : Real.cos |θ - (unitAngle u + δ - 2 * Real.pi)| = 1 := by
        rcases le_or_gt 0 (θ - (unitAngle u + δ - 2 * Real.pi)) with hp | hn
        · rwa [abs_of_nonneg hp]
        · rw [abs_of_neg hn, Real.cos_neg]; exact hdiff2
      rcases le_or_gt |θ - (unitAngle u + δ - 2 * Real.pi)| Real.pi with hle | hgt
      · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_of_lt hpos, hle⟩ hpos
        rw [Real.cos_zero] at this; linarith
      · have h2 : 0 < 2 * Real.pi - |θ - (unitAngle u + δ - 2 * Real.pi)| := by linarith
        have h3 : 2 * Real.pi - |θ - (unitAngle u + δ - 2 * Real.pi)| ≤ Real.pi := by linarith
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_of_lt h2, h3⟩ h2
        rw [Real.cos_zero, Real.cos_two_pi_sub] at this; linarith
  unfold ccwAngle
  rcases hmod with h1 | h2'
  · rw [show unitAngle (polarVec (unitAngle u + δ)) = unitAngle u + δ from h1,
      ite_eq_left (by linarith)]; ring
  · rw [show unitAngle (polarVec (unitAngle u + δ)) = unitAngle u + δ - 2 * Real.pi from h2',
      ite_eq_right (by linarith)]; ring

/-- Every unit vector `v` equals `polarVec (unitAngle u + ccwAngle u v)`. -/
lemma eq_polarVec_ccwAngle {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    v = polarVec (unitAngle u + ccwAngle u v) := by
  apply unit_eq_of_unitAngle_eq hv (polarVec_unit _)
  have h1 := ccwAngle_polarVec_of_Ioo hu (ccwAngle_mem_Ico hu hv).1 (ccwAngle_mem_Ico hu hv).2
  set θ' := unitAngle (polarVec (unitAngle u + ccwAngle u v))
  have hub := unitAngle_mem_Ico hu
  have hvb := unitAngle_mem_Ico hv
  have hpb : 0 ≤ θ' ∧ θ' < 2 * Real.pi := unitAngle_mem_Ico (polarVec_unit _)
  have h1' : (if 0 ≤ θ' - unitAngle u then θ' - unitAngle u else θ' - unitAngle u + 2 * Real.pi) =
             (if 0 ≤ unitAngle v - unitAngle u then unitAngle v - unitAngle u
              else unitAngle v - unitAngle u + 2 * Real.pi) := h1
  split_ifs at h1' <;> linarith

/-- Every vertex `P.v i` has a positive clearance radius `δ > 0` inside which `P.boundary`
consists solely of the two incident edges `[v_i, v_{next}]` and `[v_{prev}, v_i]`. -/
lemma vertex_clearance (P : SimplePoly) (i : Fin P.verts.length) :
    ∃ δ > 0, δ < dist (P.v i) (P.v (P.next i)) ∧ δ < dist (P.v i) (P.v (P.prev i)) ∧
      ∀ z : Plane, dist z (P.v i) < δ → z ∈ P.boundary →
        z ∈ closedSeg (P.v i) (P.v (P.next i)) ∨ z ∈ closedSeg (P.v (P.prev i)) (P.v i) := by
  have hper : ∀ j : Fin P.verts.length,
      ∃ r > 0, j ≠ i → j ≠ P.prev i → ∀ z : Plane, dist z (P.v i) < r →
        z ∉ closedSeg (P.v j) (P.v (P.next j)) := by
    intro j
    by_cases hij : j = i ∨ j = P.prev i
    · refine ⟨1, zero_lt_one, fun h1 h2 => False.elim (hij.elim h1 h2)⟩
    · push Not at hij
      have hnot : P.v i ∉ closedSeg (P.v j) (P.v (P.next j)) := by
        intro hmem
        have hni_ne_j : P.next i ≠ j := by
          intro h
          have hshared : closedSeg (P.v i) (P.v (P.next i)) ∩
              closedSeg (P.v j) (P.v (P.next j)) = {P.v j} :=
            (P.edges_disjoint i j (Ne.symm hij.1)).2 h
          have hmem' : P.v i ∈ ({P.v j} : Set Plane) := by
            rw [← hshared]; exact ⟨left_mem_closedSeg _ _, hmem⟩
          exact hij.1 (P.v_inj (Set.mem_singleton_iff.mp hmem')).symm
        have hnj_ne_i : P.next j ≠ i := fun h => hij.2 (by rw [← h, P.prev_next])
        have hdisj := (P.edges_disjoint i j (Ne.symm hij.1)).1 ⟨hni_ne_j, hnj_ne_i⟩
        exact Set.disjoint_left.mp hdisj (left_mem_closedSeg _ _) hmem
      have hopen : IsOpen (closedSeg (P.v j) (P.v (P.next j)))ᶜ := (isClosed_closedSeg _ _).isOpen_compl
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (P.v i) hnot
      exact ⟨r, hr, fun _ _ z hz => hball (Metric.mem_ball.mpr hz)⟩
  choose rf hrpos hrspec using hper
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let rs : Finset ℝ := Finset.univ.image rf
  set rmin := rs.min' (hne.image rf)
  have hrmin : 0 < rmin := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem rs (hne.image rf))
    change 0 < rs.min' (hne.image rf)
    rw [← hj]; exact hrpos j
  set δ := min (min (dist (P.v i) (P.v (P.next i)) / 2) (dist (P.v i) (P.v (P.prev i)) / 2)) rmin
  have hd1 : 0 < dist (P.v i) (P.v (P.next i)) := dist_pos.mpr (P.v_ne_next i)
  have hd2 : 0 < dist (P.v i) (P.v (P.prev i)) := dist_pos.mpr (P.v_ne_prev i)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) hrmin
  refine ⟨δ, hδ, ?_, ?_, fun z hz hmem => ?_⟩
  · have : δ ≤ dist (P.v i) (P.v (P.next i)) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · have : δ ≤ dist (P.v i) (P.v (P.prev i)) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    by_cases h1 : j = i
    · left; subst h1; exact hj
    · by_cases h2 : j = P.prev i
      · right; subst h2; simpa [P.next_prev i] using hj
      · exfalso
        have hlt : dist z (P.v i) < rf j :=
          lt_of_lt_of_le hz (le_trans (min_le_right _ _)
            (Finset.min'_le rs (rf j) (Finset.mem_image_of_mem rf (Finset.mem_univ j))))
        exact hrspec j h1 h2 z hlt hj

set_option maxHeartbeats 800000 in
/-- **Local Sector Invariance at a Vertex `i`:**
Inside the clearance ball `B(P.v i, δ)` of vertex `i`, if two unit directions `u₁, u₂` lie in
the SAME open sector (both strictly in `(0, polyAngle P i)` OR both strictly in `(polyAngle P i, 2π)`),
and `0 < r₁, r₂ < δ`, then `inPoly P (P.v i + r₁ • u₁) = inPoly P (P.v i + r₂ • u₂)`! -/
lemma inPoly_local_sector_eq (P : SimplePoly) (i : Fin P.verts.length)
    {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ z : Plane, dist z (P.v i) < δ → z ∈ P.boundary →
      z ∈ closedSeg (P.v i) (P.v (P.next i)) ∨ z ∈ closedSeg (P.v (P.prev i)) (P.v i))
    {u₁ u₂ : Plane} (hu₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1) (hu₂ : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ < δ) (hr₂ : 0 < r₂) (hr₂' : r₂ < δ)
    (hsame : (0 < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₁ ∧
              ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₁ < P.polyAngle i ∧
              0 < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₂ ∧
              ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₂ < P.polyAngle i) ∨
             (P.polyAngle i < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₁ ∧
              P.polyAngle i < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u₂)) :
    inPoly P (P.v i + r₁ • u₁) = inPoly P (P.v i + r₂ • u₂) := by
  set uout := dirVec (P.v i) (P.v (P.next i))
  set uin := dirVec (P.v i) (P.v (P.prev i))
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i)
  have hin : uin 0 ^ 2 + uin 1 ^ 2 = 1 := dirVec_unit (P.v_ne_prev i)
  -- Helper: any point v_i + r • u with 0 < r < δ and u ≠ uout, u ≠ uin avoids P.boundary
  have not_on_bd : ∀ (u : Plane) (r : ℝ), u 0 ^ 2 + u 1 ^ 2 = 1 → 0 < r → r < δ →
      u ≠ uout → u ≠ uin → P.v i + r • u ∉ P.boundary := by
    intro u r hu hr hr' h1 h2 hmem
    have hdist : dist (P.v i + r • u) (P.v i) = r := dist_add_smul_unit _ _ hu (le_of_lt hr)
    have hne : P.v i + r • u ≠ P.v i := fun heq => by rw [heq, dist_self] at hdist; linarith
    have hdir : dirVec (P.v i) (P.v i + r • u) = u := dirVec_add_smul_unit _ _ hu hr
    rcases hclear _ (by linarith) hmem with hseg1 | hseg2
    · exact h1 (by rw [← hdir]; exact dirVec_of_mem_closedSeg hseg1 hne (P.v_ne_next i))
    · rw [closedSeg_symm] at hseg2
      exact h2 (by rw [← hdir]; exact dirVec_of_mem_closedSeg hseg2 hne (P.v_ne_prev i))
  -- Radial step: v_i + r • u connects to v_i + (δ/2) • u inside the open ray
  have radial : ∀ (u : Plane) (r : ℝ), u 0 ^ 2 + u 1 ^ 2 = 1 → 0 < r → r < δ →
      u ≠ uout → u ≠ uin → inPoly P (P.v i + r • u) = inPoly P (P.v i + (δ / 2) • u) := by
    intro u r hu hr hr' h1 h2
    apply inPoly_segment_inv P
    rw [Set.disjoint_left]
    rintro z ⟨t, ht0, ht1, rfl⟩ hz
    set rho := (1 - t) * r + t * (δ / 2)
    have hrho_pos : 0 < rho := by
      dsimp only [rho]; rcases eq_or_lt_of_le ht0 with rfl | htp <;> nlinarith
    have hrho_lt : rho < δ := by
      dsimp only [rho]; rcases eq_or_lt_of_le ht0 with rfl | htp <;> nlinarith
    have hzeq : (1 - t) • (P.v i + r • u) + t • (P.v i + (δ / 2) • u) = P.v i + rho • u := by
      ext k; simp only [rho, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hzeq] at hz
    exact not_on_bd u rho hu hrho_pos hrho_lt h1 h2 hz
  have hu₁_ne : u₁ ≠ uout ∧ u₁ ≠ uin := by
    constructor
    · rintro rfl; rw [ccwAngle_self] at hsame
      rcases hsame with ⟨h, _, _, _⟩ | ⟨h, _⟩ <;> linarith [(P.polyAngle_mem_Ioo i).1]
    · rintro rfl
      change _ at hsame
      rcases hsame with ⟨_, h, _, _⟩ | ⟨h, _⟩ <;> simp only [SimplePoly.polyAngle] at h <;> linarith
  have hu₂_ne : u₂ ≠ uout ∧ u₂ ≠ uin := by
    constructor
    · rintro rfl; rw [ccwAngle_self] at hsame
      rcases hsame with ⟨_, _, h, _⟩ | ⟨_, h⟩ <;> linarith [(P.polyAngle_mem_Ioo i).1]
    · rintro rfl
      rcases hsame with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> simp only [SimplePoly.polyAngle] at h <;> linarith
  rw [radial u₁ r₁ hu₁ hr₁ hr₁' hu₁_ne.1 hu₁_ne.2,
      radial u₂ r₂ hu₂ hr₂ hr₂' hu₂_ne.1 hu₂_ne.2]
  -- Now connect P.v i + (δ/2) • u₁ and P.v i + (δ/2) • u₂ along a circular arc γ(α)!
  set α₁ := ccwAngle uout u₁
  set α₂ := ccwAngle uout u₂
  have hα₁_b := ccwAngle_mem_Ico hout hu₁
  have hα₂_b := ccwAngle_mem_Ico hout hu₂
  set lo := min α₁ α₂
  set hi := max α₁ α₂
  let γ : ℝ → Plane := fun α => P.v i + (δ / 2) • polarVec (unitAngle uout + α)
  have hconn : IsPreconnected (γ '' Set.Icc lo hi) :=
    isPreconnected_Icc.image γ (by
      have hpc : Continuous (fun α : ℝ => polarVec (unitAngle uout + α)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)
      fun_prop)
  have hdisj : Disjoint (γ '' Set.Icc lo hi) P.boundary := by
    rw [Set.disjoint_left]
    rintro _ ⟨α, ⟨hlo, hhi⟩, rfl⟩ hz
    have hα_pos : 0 < α ∧ α < 2 * Real.pi ∧ α ≠ P.polyAngle i := by
      rcases hsame with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le (lt_min h1 h3) hlo,
               lt_trans (lt_of_le_of_lt hhi (max_lt h2 h4)) (P.polyAngle_mem_Ioo i).2,
               ne_of_lt (lt_of_le_of_lt hhi (max_lt h2 h4))⟩
      · exact ⟨lt_trans (P.polyAngle_mem_Ioo i).1 (lt_of_lt_of_le (lt_min h1 h2) hlo),
               lt_of_le_of_lt hhi (max_lt hα₁_b.2 hα₂_b.2),
               ne_of_gt (lt_of_lt_of_le (lt_min h1 h2) hlo)⟩
    have hccw := ccwAngle_polarVec_of_Ioo hout (le_of_lt hα_pos.1) hα_pos.2.1
    apply not_on_bd (polarVec (unitAngle uout + α)) (δ / 2) (polarVec_unit _) (by positivity)
      (by linarith) ?_ ?_ hz
    · intro h; rw [h, ccwAngle_self] at hccw; linarith [hα_pos.1]
    · intro h; rw [h] at hccw; exact hα_pos.2.2 hccw.symm
  have hp1 : P.v i + (δ / 2) • u₁ ∈ γ '' Set.Icc lo hi :=
    ⟨α₁, ⟨min_le_left _ _, le_max_left _ _⟩, by simp only [γ]; rw [← eq_polarVec_ccwAngle hout hu₁]⟩
  have hp2 : P.v i + (δ / 2) • u₂ ∈ γ '' Set.Icc lo hi :=
    ⟨α₂, ⟨min_le_right _ _, le_max_right _ _⟩, by simp only [γ]; rw [← eq_polarVec_ccwAngle hout hu₂]⟩
  exact inPoly_eq_of_isPreconnected P hconn hdisj hp1 hp2

/-- Canonical representative value of `inPoly P` on the open LEFT (interior) sector of vertex `i`. -/
noncomputable def leftValAt (P : SimplePoly) (i : Fin P.verts.length) : Bool :=
  let δ := Classical.choose (vertex_clearance P i)
  let uout := dirVec (P.v i) (P.v (P.next i))
  inPoly P (P.v i + (δ / 2) • polarVec (unitAngle uout + P.polyAngle i / 2))

/-- Canonical representative value of `inPoly P` on the open RIGHT (exterior) sector of vertex `i`. -/
noncomputable def rightValAt (P : SimplePoly) (i : Fin P.verts.length) : Bool :=
  let δ := Classical.choose (vertex_clearance P i)
  let uout := dirVec (P.v i) (P.v (P.next i))
  inPoly P (P.v i + (δ / 2) • polarVec (unitAngle uout + (P.polyAngle i + 2 * Real.pi) / 2))

/-- Every point `P.v i + r • u` in the open LEFT sector of vertex `i` (`0 < r < δ`) has
`inPoly P = leftValAt P i`. -/
lemma inPoly_eq_leftValAt (P : SimplePoly) (i : Fin P.verts.length)
    {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ z : Plane, dist z (P.v i) < δ → z ∈ P.boundary →
      z ∈ closedSeg (P.v i) (P.v (P.next i)) ∨ z ∈ closedSeg (P.v (P.prev i)) (P.v i))
    {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr' : r < δ)
    (hleft : 0 < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u ∧
             ccwAngle (dirVec (P.v i) (P.v (P.next i))) u < P.polyAngle i) :
    inPoly P (P.v i + r • u) = leftValAt P i := by
  set δ₀ := Classical.choose (vertex_clearance P i)
  have hspec := Classical.choose_spec (vertex_clearance P i)
  have hδ₀ : 0 < δ₀ := hspec.1
  have hclear₀ := hspec.2.2.2
  set uout := dirVec (P.v i) (P.v (P.next i))
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i)
  set umid := polarVec (unitAngle uout + P.polyAngle i / 2)
  have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
  have hmid_ang : ccwAngle uout umid = P.polyAngle i / 2 :=
    ccwAngle_polarVec_of_Ioo hout (by linarith [(P.polyAngle_mem_Ioo i).1])
      (by linarith [(P.polyAngle_mem_Ioo i).2])
  have hmid_left : 0 < ccwAngle uout umid ∧ ccwAngle uout umid < P.polyAngle i := by
    rw [hmid_ang]; constructor <;> linarith [(P.polyAngle_mem_Ioo i).1]
  set rmin := min (r / 2) (δ₀ / 4)
  have hrmin : 0 < rmin := lt_min (by positivity) (by positivity)
  have h1 := inPoly_local_sector_eq P i hδ hclear hu hmid_u (r₁ := r) (r₂ := rmin) hr hr' hrmin
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (Or.inl ⟨hleft.1, hleft.2, hmid_left.1, hmid_left.2⟩)
  have h2 := inPoly_local_sector_eq P i hδ₀ hclear₀ hmid_u hmid_u (r₁ := rmin) (r₂ := δ₀ / 2) hrmin
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) (by positivity) (by linarith)
    (Or.inl ⟨hmid_left.1, hmid_left.2, hmid_left.1, hmid_left.2⟩)
  exact h1.trans h2

/-- Every point `P.v i + r • u` in the open RIGHT sector of vertex `i` (`0 < r < δ`) has
`inPoly P = rightValAt P i`. -/
lemma inPoly_eq_rightValAt (P : SimplePoly) (i : Fin P.verts.length)
    {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ z : Plane, dist z (P.v i) < δ → z ∈ P.boundary →
      z ∈ closedSeg (P.v i) (P.v (P.next i)) ∨ z ∈ closedSeg (P.v (P.prev i)) (P.v i))
    {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {r : ℝ} (hr : 0 < r) (hr' : r < δ)
    (hright : P.polyAngle i < ccwAngle (dirVec (P.v i) (P.v (P.next i))) u) :
    inPoly P (P.v i + r • u) = rightValAt P i := by
  set δ₀ := Classical.choose (vertex_clearance P i)
  have hspec := Classical.choose_spec (vertex_clearance P i)
  have hδ₀ : 0 < δ₀ := hspec.1
  have hclear₀ := hspec.2.2.2
  set uout := dirVec (P.v i) (P.v (P.next i))
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i)
  set umid := polarVec (unitAngle uout + (P.polyAngle i + 2 * Real.pi) / 2)
  have hmid_u : umid 0 ^ 2 + umid 1 ^ 2 = 1 := polarVec_unit _
  have hmid_ang : ccwAngle uout umid = (P.polyAngle i + 2 * Real.pi) / 2 :=
    ccwAngle_polarVec_of_Ioo hout (by linarith [(P.polyAngle_mem_Ioo i).1, Real.pi_pos])
      (by linarith [(P.polyAngle_mem_Ioo i).2])
  have hmid_right : P.polyAngle i < ccwAngle uout umid := by
    rw [hmid_ang]; linarith [(P.polyAngle_mem_Ioo i).2]
  set rmin := min (r / 2) (δ₀ / 4)
  have hrmin : 0 < rmin := lt_min (by positivity) (by positivity)
  have h1 := inPoly_local_sector_eq P i hδ hclear hu hmid_u (r₁ := r) (r₂ := rmin) hr hr' hrmin
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (Or.inr ⟨hright, hmid_right⟩)
  have h2 := inPoly_local_sector_eq P i hδ₀ hclear₀ hmid_u hmid_u (r₁ := rmin) (r₂ := δ₀ / 2) hrmin
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) (by positivity) (by linarith)
    (Or.inr ⟨hmid_right, hmid_right⟩)
  exact h1.trans h2

/-- Helper: given an edge `e_i = [v_i, v_{next}]` and an inner sub-segment `[p_a, p_b] ⊂ openSeg v_i v_{next}`,
there is a tubular clearance `ε₀ > 0` keeping every point within `ε₀` of `[p_a, p_b]` disjoint from
every OTHER edge `e_j` (`j ≠ i`). -/
lemma edge_interior_clearance (P : SimplePoly) (i : Fin P.verts.length)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    ∃ ε > 0, ∀ t : ℝ, t₁ ≤ t → t ≤ t₂ → ∀ z : Plane,
      dist z ((1 - t) • P.v i + t • P.v (P.next i)) < ε →
      ∀ j : Fin P.verts.length, j ≠ i → z ∉ closedSeg (P.v j) (P.v (P.next j)) := by
  let S : Set Plane := (fun t : ℝ => (1 - t) • P.v i + t • P.v (P.next i)) '' Set.Icc t₁ t₂
  have hS_comp : IsCompact S := isCompact_Icc.image (by fun_prop)
  let otherBd : Set Plane := ⋃ (j : Fin P.verts.length) (_ : j ≠ i), closedSeg (P.v j) (P.v (P.next j))
  have hother_closed : IsClosed otherBd :=
    isClosed_iUnion_of_finite (fun j => isClosed_iUnion_of_finite (fun _ => isClosed_closedSeg _ _))
  have hdisj : Disjoint S otherBd := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ hmem
    simp only [otherBd, Set.mem_iUnion] at hmem
    obtain ⟨j, hji, hjmem⟩ := hmem
    have hti : (1 - t) • P.v i + t • P.v (P.next i) ∈ closedSeg (P.v i) (P.v (P.next i)) :=
      ⟨t, by linarith, by linarith, rfl⟩
    have hne_vi : (1 - t) • P.v i + t • P.v (P.next i) ≠ P.v i := by
      intro heq
      have hsub : t • (P.v (P.next i) - P.v i) = 0 := by
        have := congrArg (fun p => p - P.v i) heq
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk ⊢
        linarith
      rcases smul_eq_zero.mp hsub with ht0 | hdiff0
      · linarith
      · exact P.v_ne_next i (sub_eq_zero.mp hdiff0).symm
    have hne_vni : (1 - t) • P.v i + t • P.v (P.next i) ≠ P.v (P.next i) := by
      intro heq
      have hsub : (1 - t) • (P.v i - P.v (P.next i)) = 0 := by
        have := congrArg (fun p => p - P.v (P.next i)) heq
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk ⊢
        linarith
      rcases smul_eq_zero.mp hsub with ht0 | hdiff0
      · linarith
      · exact P.v_ne_next i (sub_eq_zero.mp hdiff0)
    by_cases hni : P.next i = j
    · have hinter : closedSeg (P.v i) (P.v (P.next i)) ∩
          closedSeg (P.v j) (P.v (P.next j)) = {P.v j} :=
        (P.edges_disjoint i j (Ne.symm hji)).2 hni
      have hmem' : (1 - t) • P.v i + t • P.v (P.next i) ∈ ({P.v j} : Set Plane) := by
        rw [← hinter]; exact ⟨hti, hjmem⟩
      rw [← hni] at hmem'
      exact hne_vni (Set.mem_singleton_iff.mp hmem')
    · by_cases hnj : P.next j = i
      · have hinter : closedSeg (P.v j) (P.v (P.next j)) ∩
            closedSeg (P.v i) (P.v (P.next i)) = {P.v i} :=
          (P.edges_disjoint j i hji).2 hnj
        have hmem' : (1 - t) • P.v i + t • P.v (P.next i) ∈ ({P.v i} : Set Plane) := by
          rw [← hinter]; exact ⟨hjmem, hti⟩
        exact hne_vi (Set.mem_singleton_iff.mp hmem')
      · exact Set.disjoint_left.mp ((P.edges_disjoint i j (Ne.symm hji)).1 ⟨hni, hnj⟩) hti hjmem
  -- For every point x ∈ S, x ∈ otherBdᶜ (open), so some ball B(x, r_x) ⊆ otherBdᶜ.
  -- By compactness of S, take finite subcover of half-balls!
  have hopen : ∀ x ∈ S, ∃ r > 0, Metric.ball x (2 * r) ⊆ otherBdᶜ := by
    intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hother_closed.isOpen_compl x
      (Set.disjoint_left.mp hdisj hx)
    exact ⟨R / 2, by positivity, by rwa [show 2 * (R / 2) = R by ring]⟩
  choose rf hrpos hrsub using fun x : S => hopen x.1 x.2
  have hcov : S ⊆ ⋃ x : S, Metric.ball x.1 (rf x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrpos ⟨x, hx⟩)⟩
  obtain ⟨F, hFcov⟩ := hS_comp.elim_finite_subcover (fun x : S => Metric.ball x.1 (rf x))
    (fun _ => Metric.isOpen_ball) hcov
  have hSne : S.Nonempty := ⟨(1 - t₁) • P.v i + t₁ • P.v (P.next i), t₁, ⟨le_rfl, ht12⟩, rfl⟩
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    have := hFcov hx; simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, _⟩ := this; exact ⟨y, hy⟩
  let rs : Finset ℝ := F.image rf
  set ε := rs.min' (hFne.image rf)
  have hε : 0 < ε := by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.min'_mem rs (hFne.image rf))
    change 0 < rs.min' (hFne.image rf)
    rw [← hy]; exact hrpos y
  refine ⟨ε, hε, fun t ht1 ht2 z hz j hji hjmem => ?_⟩
  have hxS : (1 - t) • P.v i + t • P.v (P.next i) ∈ S := ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hxF := hFcov hxS
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨y, hyF, hxy⟩ := hxF
  have hε_le : ε ≤ rf y := Finset.min'_le rs (rf y) (Finset.mem_image_of_mem rf hyF)
  have hzy : dist z y.1 < 2 * rf y := by
    have htri := dist_triangle z ((1 - t) • P.v i + t • P.v (P.next i)) y.1
    rw [Metric.mem_ball] at hxy
    linarith
  have hnot_other : z ∉ otherBd := hrsub y (Metric.mem_ball.mpr hzy)
  exact hnot_other (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji, hjmem⟩⟩)

lemma sq_eq_imp_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith

lemma sq_eq_sum_lt {x r e d : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (he : 0 < e)
    (hrd : r ≤ d / 4) (hed : e ≤ d / 4) (h : x ^ 2 = r ^ 2 + e ^ 2) : 0 < x ∧ x < d := by
  constructor <;> nlinarith

/-- Helper: small positive angle bound `ccwAngle u (dirVec p (p + r • u + ε • rot90 u)) < α`
for any `0 < α ≤ π/2` whenever `0 < ε < r * sin α`. -/
lemma ccwAngle_tiny_left_lt {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    {r ε α : ℝ} (hr : 0 < r) (hε : 0 < ε) (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hbound : ε < r * Real.sin α) :
    0 < ccwAngle u (dirVec 0 (r • u + ε • rot90 u)) ∧
    ccwAngle u (dirVec 0 (r • u + ε • rot90 u)) < α := by
  set w := dirVec 0 (r • u + ε • rot90 u)
  set v := r • u + ε • rot90 u
  have hv_norm_sq : dist (0 : Plane) v ^ 2 = r ^ 2 + ε ^ 2 := by
    rw [plane_dist_sq]
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, rot90, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hu]
  have hv_ne : (0 : Plane) ≠ v := by
    intro h; rw [← h, dist_self] at hv_norm_sq; nlinarith
  have hw_u : w 0 ^ 2 + w 1 ^ 2 = 1 := dirVec_unit hv_ne
  have hd_pos : 0 < dist (0 : Plane) v := dist_pos.mpr hv_ne
  have hd_gt_r : r < dist (0 : Plane) v := by nlinarith
  have hcross : cross2 u w = ε / dist (0 : Plane) v := by
    simp only [w, dirVec, sub_zero, v, cross2_smul_right, cross2_add_right, cross2_self,
      cross2_self_rot90, hu, mul_zero, zero_add, mul_one, one_div]
    ring
  have hdot : dot2 u w = r / dist (0 : Plane) v := by
    simp only [w, dirVec, sub_zero, v, dot2_smul_right, dot2_add_right, dot2_self_rot90,
      mul_zero, add_zero, one_div]
    have hdot_self : dot2 u u = 1 := by unfold dot2; linarith
    rw [hdot_self]; ring
  have hsin_pos : 0 < Real.sin (ccwAngle u w) := by
    rw [sin_ccwAngle hu hw_u, hcross]; positivity
  have hcos_pos : 0 < Real.cos (ccwAngle u w) := by
    rw [cos_ccwAngle hu hw_u, hdot]; positivity
  have hθ_lt_pi : 0 < ccwAngle u w ∧ ccwAngle u w < Real.pi :=
    (ccwAngle_lt_pi_iff hu hw_u).mpr (by rw [hcross]; positivity)
  have hθ_lt_half : ccwAngle u w < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle : Real.cos (ccwAngle u w) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hθ_lt_pi.2, Real.pi_pos])
    linarith
  have hsin_lt : Real.sin (ccwAngle u w) < Real.sin α := by
    rw [sin_ccwAngle hu hw_u, hcross, div_lt_iff₀ hd_pos]
    have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
    nlinarith
  refine ⟨hθ_lt_pi.1, ?_⟩
  by_contra hge; push Not at hge
  have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hα⟩ ⟨by linarith, le_of_lt hθ_lt_half⟩ hge
  linarith

/-- Symmetric tiny CW angle bound: `2π - α < ccwAngle u (dirVec 0 (r • u - ε • rot90 u)) < 2π`. -/
lemma ccwAngle_tiny_right_gt {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    {r ε α : ℝ} (hr : 0 < r) (hε : 0 < ε) (hα0 : 0 < α) (hα : α ≤ Real.pi / 2)
    (hbound : ε < r * Real.sin α) :
    2 * Real.pi - α < ccwAngle u (dirVec 0 (r • u - ε • rot90 u)) := by
  set w := dirVec 0 (r • u - ε • rot90 u)
  set v := r • u - ε • rot90 u
  have hv_norm_sq : dist (0 : Plane) v ^ 2 = r ^ 2 + ε ^ 2 := by
    rw [plane_dist_sq]
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, rot90, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hu]
  have hv_ne : (0 : Plane) ≠ v := by
    intro h; rw [← h, dist_self] at hv_norm_sq; nlinarith
  have hw_u : w 0 ^ 2 + w 1 ^ 2 = 1 := dirVec_unit hv_ne
  have hd_pos : 0 < dist (0 : Plane) v := dist_pos.mpr hv_ne
  have hd_gt_r : r < dist (0 : Plane) v := by nlinarith
  have hcross : cross2 u w = -(ε / dist (0 : Plane) v) := by
    simp only [w, dirVec, sub_zero, v, cross2_smul_right, cross2_sub_right, cross2_self,
      cross2_self_rot90, hu, mul_zero, zero_sub, mul_one, one_div]
    ring
  have hdot : dot2 u w = r / dist (0 : Plane) v := by
    simp only [w, dirVec, sub_zero, v, dot2_smul_right, dot2_sub_right, dot2_self_rot90,
      mul_zero, sub_zero, one_div]
    have hdot_self : dot2 u u = 1 := by unfold dot2; linarith
    rw [hdot_self]; ring
  have hθ_gt_pi : Real.pi < ccwAngle u w :=
    (ccwAngle_gt_pi_iff hu hw_u).mpr (by rw [hcross]; linarith [div_pos hε hd_pos])
  have hθ_b := ccwAngle_mem_Ico hu hw_u
  set φ := 2 * Real.pi - ccwAngle u w
  have hφ_pos : 0 < φ := by linarith
  have hφ_lt_pi : φ < Real.pi := by linarith
  have hcos_φ : Real.cos φ = r / dist (0 : Plane) v := by
    rw [show φ = 2 * Real.pi - ccwAngle u w from rfl, Real.cos_two_pi_sub, cos_ccwAngle hu hw_u, hdot]
  have hsin_φ : Real.sin φ = ε / dist (0 : Plane) v := by
    rw [show φ = 2 * Real.pi - ccwAngle u w from rfl, Real.sin_two_pi_sub, sin_ccwAngle hu hw_u, hcross]
    ring
  have hφ_lt_half : φ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle : Real.cos φ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hφ_lt_pi, Real.pi_pos])
    have hpos : 0 < r / dist (0 : Plane) v := by positivity
    linarith
  have hsin_lt : Real.sin φ < Real.sin α := by
    rw [hsin_φ, div_lt_iff₀ hd_pos]
    have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
    nlinarith
  have hφ_lt_α : φ < α := by
    by_contra hge; push Not at hge
    have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hα⟩ ⟨by linarith, le_of_lt hφ_lt_half⟩ hge
    linarith
  linarith

/-- **Edge Connector Lemma:** Stepping along a tiny left (or right) tubular offset of edge `e_i`
proves `leftValAt P i = leftValAt P (P.next i)` and `rightValAt P i = rightValAt P (P.next i)`! -/
lemma leftValAt_next_and_rightValAt_next (P : SimplePoly) (i : Fin P.verts.length) :
    leftValAt P i = leftValAt P (P.next i) ∧ rightValAt P i = rightValAt P (P.next i) := by
  set j := P.next i
  have hprev_j : P.prev j = i := P.prev_next i
  obtain ⟨δi, hδi, hδi_n, _, hclear_i⟩ := vertex_clearance P i
  obtain ⟨δj, hδj, _, hδj_p, hclear_j⟩ := vertex_clearance P j
  set d := dist (P.v i) (P.v j)
  have hd : 0 < d := dist_pos.mpr (P.v_ne_next i)
  set u := dirVec (P.v i) (P.v j)
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i)
  set n := rot90 u
  have hn : n 0 ^ 2 + n 1 ^ 2 = 1 := rot90_unit hu
  set r := min (min (δi / 4) (δj / 4)) (d / 4)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr_d : r / d ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)]
    have : r ≤ d / 4 := min_le_right _ _
    linarith
  obtain ⟨ε₀, hε₀, hedge_clear⟩ := edge_interior_clearance P i
    (t₁ := r / d) (t₂ := 1 - r / d) (by positivity) (by linarith) (by linarith [div_pos hr hd])
  -- Choose α small enough for BOTH left and right sectors at i and j!
  set θi := P.polyAngle i
  set θj := P.polyAngle j
  have hθi := P.polyAngle_mem_Ioo i
  have hθj := P.polyAngle_mem_Ioo j
  set α := min (min (min (θi / 2) ((2 * Real.pi - θi) / 2))
                    (min (θj / 2) ((2 * Real.pi - θj) / 2))) (Real.pi / 4)
  have hα0 : 0 < α := lt_min (lt_min (lt_min (by linarith) (by linarith))
                                     (lt_min (by linarith) (by linarith))) (by positivity)
  have hα_le : α ≤ Real.pi / 2 := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  set ε := min (min (ε₀ / 2) (min (δi / 4) (δj / 4))) (r * Real.sin α / 2)
  have hε : 0 < ε := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (by positivity)
  -- Helper: segment shifted by s • n (for s = ±ε) avoids P.boundary!
  have hdiff_ij : P.v j - P.v i = d • u := dirVec_eq_smul (P.v_ne_next i)
  have seg_disj : ∀ s : ℝ, |s| = ε →
      Disjoint (closedSeg (P.v i + r • u + s • n) (P.v j - r • u + s • n)) P.boundary := by
    intro s hs
    rw [Set.disjoint_left]
    rintro z ⟨lam, hlam0, hlam1, rfl⟩ hz
    set t := (1 - lam) * (r / d) + lam * (1 - r / d)
    have ht1 : r / d ≤ t := by nlinarith
    have ht2 : t ≤ 1 - r / d := by nlinarith
    have hbase_eq : (1 - lam) • (P.v i + r • u + s • n) + lam • (P.v j - r • u + s • n) =
        ((1 - t) • P.v i + t • P.v j) + s • n := by
      ext c
      have hc := congrArg (fun p : Plane => p c) hdiff_ij
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
      simp only [t, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hd' : d ≠ 0 := ne_of_gt hd
      have hru : r * u c = (r / d) * (P.v j c - P.v i c) := by
        rw [hc]; field_simp [hd']
      rw [hru]; ring
    rw [hbase_eq] at hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    by_cases hki : k = i
    · rcases hki with rfl
      obtain ⟨τ, _, _, hτ⟩ := hk
      have hcross := congrArg (fun p : Plane => cross2 u (p - P.v k)) hτ
      have hLHS : cross2 u (((1 - t) • P.v k + t • P.v j) + s • n - P.v k) = s := by
        have h1 : ((1 - t) • P.v k + t • P.v j) + s • n - P.v k =
            (t * d) • u + s • n := by
          ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ij
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have : t * (P.v j c - P.v k c) = t * d * u c := by rw [hc]; ring
          linarith
        rw [h1, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self,
          cross2_self_rot90, hu]; ring
      have hRHS : cross2 u ((1 - τ) • P.v k + τ • P.v j - P.v k) = 0 := by
        have h1 : (1 - τ) • P.v k + τ • P.v j - P.v k = (τ * d) • u := by
          ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ij
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have : τ * (P.v j c - P.v k c) = τ * d * u c := by rw [hc]; ring
          linarith
        rw [h1, cross2_smul_right, cross2_self, mul_zero]
      rw [hLHS, hRHS] at hcross
      rw [hcross, abs_zero] at hs; linarith
    · have hdist : dist (((1 - t) • P.v i + t • P.v j) + s • n) ((1 - t) • P.v i + t • P.v j) < ε₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
        have hn1 : ‖n‖ = 1 := by
          have hsq : ‖n‖ ^ 2 = 1 := by
            have := plane_dist_sq n 0; rw [dist_zero_right] at this
            simp only [PiLp.zero_apply, sub_zero] at this; nlinarith [hn]
          nlinarith [norm_nonneg n]
        rw [hn1, mul_one]
        have : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact hedge_clear t ht1 ht2 _ hdist k hki hk
  -- Helper: endpoint distance < δi (at i) and < δj (at j)
  have hrad_sq : ∀ s : ℝ, |s| = ε →
      dist (P.v i + r • u + s • n) (P.v i) < δi ∧
      dist (P.v j - r • u + s • n) (P.v j) < δj ∧
      0 < dist (P.v i + r • u + s • n) (P.v i) ∧
      0 < dist (P.v j - r • u + s • n) (P.v j) := by
    intro s hs
    have hs2 : s ^ 2 = ε ^ 2 := by rw [← sq_abs s, hs]
    have hdi2 : dist (P.v i + r • u + s • n) (P.v i) ^ 2 = r ^ 2 + ε ^ 2 := by
      rw [plane_dist_sq]
      simp only [n, rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (r ^ 2 + s ^ 2) * hu + hs2
    have hdj2 : dist (P.v j - r • u + s • n) (P.v j) ^ 2 = r ^ 2 + ε ^ 2 := by
      rw [plane_dist_sq]
      simp only [n, rot90, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (r ^ 2 + s ^ 2) * hu + hs2
    have hri : r ≤ δi / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hrj : r ≤ δj / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεi : ε ≤ δi / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hεj : ε ≤ δj / 4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hi_b := sq_eq_sum_lt dist_nonneg hr hε hri hεi hdi2
    have hj_b := sq_eq_sum_lt dist_nonneg hr hε hrj hεj hdj2
    exact ⟨hi_b.2, hj_b.2, hi_b.1, hj_b.1⟩
  have hε_bound : ε < r * Real.sin α := by
    have : ε ≤ r * Real.sin α / 2 := min_le_right _ _
    linarith
  have hα_θi : α < θi := lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) (by linarith)
  have hα_θi' : α < 2 * Real.pi - θi := lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) (by linarith)
  have hα_θj : α < θj := lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by linarith)
  have hα_θj' : α < 2 * Real.pi - θj := lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by linarith)
  have huj : dirVec (P.v j) (P.v (P.prev j)) = -u := by
    rw [hprev_j]; exact dirVec_symm (P.v i) (P.v j)
  have hrot_neg : rot90 (-u) = -n := by
    ext k; fin_cases k <;> simp [n, rot90]
  have huout_j : dirVec (P.v j) (P.v (P.next j)) 0 ^ 2 + dirVec (P.v j) (P.v (P.next j)) 1 ^ 2 = 1 :=
    dirVec_unit (P.v_ne_next j)
  -- Helper: relate ccwAngle (uout j) w to ccwAngle (-u) w via ccwAngle_add!
  constructor
  · -- LEFT side: s = +ε
    have hs : |ε| = ε := abs_of_pos hε
    obtain ⟨hdi_lt, hdj_lt, hdi_pos, hdj_pos⟩ := hrad_sq ε hs
    have hseg := inPoly_segment_inv P (seg_disj ε hs)
    set wi := dirVec (P.v i) (P.v i + r • u + ε • n)
    set wj := dirVec (P.v j) (P.v j - r • u + ε • n)
    have hwi_eq : wi = dirVec 0 (r • u + ε • rot90 u) := by
      have hsub : (P.v i + r • u + ε • n) - P.v i = r • u + ε • rot90 u := by
        ext k; simp [n]; ring
      have hdist : dist (P.v i) (P.v i + r • u + ε • n) = dist (0 : Plane) (r • u + ε • rot90 u) := by
        rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
      simp only [wi, dirVec, hsub, hdist, sub_zero]
    have hwj_eq : wj = dirVec 0 (r • (-u) - ε • rot90 (-u)) := by
      have hsub : (P.v j - r • u + ε • n) - P.v j = r • (-u) - ε • rot90 (-u) := by
        rw [hrot_neg]; ext k; simp [n]; ring
      have hdist : dist (P.v j) (P.v j - r • u + ε • n) = dist (0 : Plane) (r • (-u) - ε • rot90 (-u)) := by
        rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
      simp only [wj, dirVec, hsub, hdist, sub_zero]
    have hwi_ne : P.v i ≠ P.v i + r • u + ε • n := fun h => by rw [← h, dist_self] at hdi_pos; linarith
    have hwj_ne : P.v j ≠ P.v j - r • u + ε • n := fun h => by rw [← h, dist_self] at hdj_pos; linarith
    have hwi_u : wi 0 ^ 2 + wi 1 ^ 2 = 1 := dirVec_unit hwi_ne
    have hwj_u : wj 0 ^ 2 + wj 1 ^ 2 = 1 := dirVec_unit hwj_ne
    have hwi_ang := ccwAngle_tiny_left_lt hu hr hε hα0 hα_le hε_bound
    rw [← hwi_eq] at hwi_ang
    have hLHS : inPoly P (P.v i + r • u + ε • n) = leftValAt P i := by
      have hpt : P.v i + r • u + ε • n = P.v i + dist (P.v i + r • u + ε • n) (P.v i) • wi := by
        have := dirVec_eq_smul hwi_ne
        rw [dist_comm] at this
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [wi, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      rw [hpt]
      exact inPoly_eq_leftValAt P i hδi hclear_i hwi_u hdi_pos hdi_lt
        ⟨hwi_ang.1, lt_trans hwi_ang.2 hα_θi⟩
    have hwj_ang := ccwAngle_tiny_right_gt (neg_unit hu) hr hε hα0 hα_le hε_bound
    rw [← hwj_eq] at hwj_ang
    have hwj_left : 0 < ccwAngle (dirVec (P.v j) (P.v (P.next j))) wj ∧
                    ccwAngle (dirVec (P.v j) (P.v (P.next j))) wj < θj := by
      have hne_wj : wj ≠ -u := by
        intro h; rw [h, ccwAngle_self] at hwj_ang; linarith [Real.pi_pos]
      have hback : ccwAngle wj (-u) < α := by
        have := ccwAngle_add_symm (neg_unit hu) hwj_u (Ne.symm hne_wj)
        linarith
      have hback_pos : 0 < ccwAngle wj (-u) := ccwAngle_pos_of_ne hwj_u (neg_unit hu) hne_wj
      have hθj_eq : ccwAngle (dirVec (P.v j) (P.v (P.next j))) (-u) = θj := by
        simp only [θj, SimplePoly.polyAngle, huj]
      have hle : ccwAngle (dirVec (P.v j) (P.v (P.next j))) wj ≤ θj := by
        by_contra hgt; push Not at hgt
        have hadd := ccwAngle_add huout_j (neg_unit hu) hwj_u (by linarith [hθj_eq])
        rw [hθj_eq] at hadd
        have hlt2 := (ccwAngle_mem_Ico huout_j hwj_u).2
        linarith
      have hadd := ccwAngle_add huout_j hwj_u (neg_unit hu) (by linarith [hθj_eq])
      rw [hθj_eq] at hadd
      constructor <;> linarith
    have hRHS : inPoly P (P.v j - r • u + ε • n) = leftValAt P j := by
      have hpt : P.v j - r • u + ε • n = P.v j + dist (P.v j - r • u + ε • n) (P.v j) • wj := by
        have := dirVec_eq_smul hwj_ne
        rw [dist_comm] at this
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [wj, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      rw [hpt]
      exact inPoly_eq_leftValAt P j hδj hclear_j hwj_u hdj_pos hdj_lt hwj_left
    rw [← hLHS, ← hRHS]; exact hseg
  · -- RIGHT side: s = -ε
    have hs : |-ε| = ε := by rw [abs_neg, abs_of_pos hε]
    obtain ⟨hdi_lt, hdj_lt, hdi_pos, hdj_pos⟩ := hrad_sq (-ε) hs
    have hseg := inPoly_segment_inv P (seg_disj (-ε) hs)
    set wi := dirVec (P.v i) (P.v i + r • u + (-ε) • n)
    set wj := dirVec (P.v j) (P.v j - r • u + (-ε) • n)
    have hwi_eq : wi = dirVec 0 (r • u - ε • rot90 u) := by
      have hsub : (P.v i + r • u + (-ε) • n) - P.v i = r • u - ε • rot90 u := by
        ext k; simp [n]; ring
      have hdist : dist (P.v i) (P.v i + r • u + (-ε) • n) = dist (0 : Plane) (r • u - ε • rot90 u) := by
        rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
      simp only [wi, dirVec, hsub, hdist, sub_zero]
    have hwj_eq : wj = dirVec 0 (r • (-u) + ε • rot90 (-u)) := by
      have hsub : (P.v j - r • u + (-ε) • n) - P.v j = r • (-u) + ε • rot90 (-u) := by
        rw [hrot_neg]; ext k; simp [n]; ring
      have hdist : dist (P.v j) (P.v j - r • u + (-ε) • n) = dist (0 : Plane) (r • (-u) + ε • rot90 (-u)) := by
        rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
      simp only [wj, dirVec, hsub, hdist, sub_zero]
    have hwi_ne : P.v i ≠ P.v i + r • u + (-ε) • n := fun h => by rw [← h, dist_self] at hdi_pos; linarith
    have hwj_ne : P.v j ≠ P.v j - r • u + (-ε) • n := fun h => by rw [← h, dist_self] at hdj_pos; linarith
    have hwi_u : wi 0 ^ 2 + wi 1 ^ 2 = 1 := dirVec_unit hwi_ne
    have hwj_u : wj 0 ^ 2 + wj 1 ^ 2 = 1 := dirVec_unit hwj_ne
    have hwi_ang := ccwAngle_tiny_right_gt hu hr hε hα0 hα_le hε_bound
    rw [← hwi_eq] at hwi_ang
    have hLHS : inPoly P (P.v i + r • u + (-ε) • n) = rightValAt P i := by
      have hpt : P.v i + r • u + (-ε) • n = P.v i + dist (P.v i + r • u + (-ε) • n) (P.v i) • wi := by
        have := dirVec_eq_smul hwi_ne
        rw [dist_comm] at this
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [wi, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      rw [hpt]
      exact inPoly_eq_rightValAt P i hδi hclear_i hwi_u hdi_pos hdi_lt (by linarith)
    have hwj_ang := ccwAngle_tiny_left_lt (neg_unit hu) hr hε hα0 hα_le hε_bound
    rw [← hwj_eq] at hwj_ang
    have hwj_right : θj < ccwAngle (dirVec (P.v j) (P.v (P.next j))) wj := by
      have hθj_eq : ccwAngle (dirVec (P.v j) (P.v (P.next j))) (-u) = θj := by
        simp only [θj, SimplePoly.polyAngle, huj]
      by_contra hle; push Not at hle
      have hadd := ccwAngle_add huout_j hwj_u (neg_unit hu) (by linarith [hθj_eq])
      rw [hθj_eq] at hadd
      have hne_wj : wj ≠ -u := by
        intro h; rw [h, ccwAngle_self] at hwj_ang; linarith [hwj_ang.1]
      have hsym := ccwAngle_add_symm (neg_unit hu) hwj_u (Ne.symm hne_wj)
      have h1 := (ccwAngle_mem_Ico huout_j hwj_u).1
      linarith [hwj_ang.2]
    have hRHS : inPoly P (P.v j - r • u + (-ε) • n) = rightValAt P j := by
      have hpt : P.v j - r • u + (-ε) • n = P.v j + dist (P.v j - r • u + (-ε) • n) (P.v j) • wj := by
        have := dirVec_eq_smul hwj_ne
        rw [dist_comm] at this
        ext k; have hk := congrArg (fun p : Plane => p k) this
        simp only [wj, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      rw [hpt]
      exact inPoly_eq_rightValAt P j hδj hclear_j hwj_u hdj_pos hdj_lt hwj_right
    rw [← hLHS, ← hRHS]; exact hseg

/-- **Global Left/Right Side Constancy:** `leftValAt P` and `rightValAt P` are independent of vertex `i`! -/
lemma leftValAt_eq_rightValAt_eq (P : SimplePoly) (i j : Fin P.verts.length) :
    leftValAt P i = leftValAt P j ∧ rightValAt P i = rightValAt P j := by
  have step_k : ∀ k : ℕ, ∀ (a : Fin P.verts.length),
      leftValAt P a = leftValAt P ⟨(a.val + k) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ ∧
      rightValAt P a = rightValAt P ⟨(a.val + k) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ := by
    intro k
    induction k with
    | zero =>
      intro a
      have h : (⟨(a.val + 0) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ : Fin P.verts.length) = a := by
        ext; simp [Nat.mod_eq_of_lt a.isLt]
      rw [h]; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro a
      have h1 := ih a
      set b : Fin P.verts.length := ⟨(a.val + r) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩
      have h2 := leftValAt_next_and_rightValAt_next P b
      have hb : P.next b = ⟨(a.val + (r + 1)) % P.verts.length, Nat.mod_lt _ (by have := P.len_ge; omega)⟩ := by
        ext; simp only [SimplePoly.next, b]
        rw [Nat.mod_add_mod, add_assoc]
      rw [hb] at h2
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hm := P.len_ge
  have h1 := step_k i.val ⟨0, by omega⟩
  have h2 := step_k j.val ⟨0, by omega⟩
  have hi : (⟨(0 + i.val) % P.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin P.verts.length) = i := by
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  have hj : (⟨(0 + j.val) % P.verts.length, Nat.mod_lt _ (by omega)⟩ : Fin P.verts.length) = j := by
    ext; simp [Nat.mod_eq_of_lt j.isLt]
  rw [hi] at h1; rw [hj] at h2
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Global constant value of `inPoly P` on the entire left/interior side of `P`. -/
noncomputable def leftSideVal (P : SimplePoly) : Bool :=
  leftValAt P ⟨0, by have := P.len_ge; omega⟩

/-- Global constant value of `inPoly P` on the entire right/exterior side of `P`. -/
noncomputable def rightSideVal (P : SimplePoly) : Bool :=
  rightValAt P ⟨0, by have := P.len_ge; omega⟩

lemma leftValAt_eq_leftSideVal (P : SimplePoly) (i : Fin P.verts.length) :
    leftValAt P i = leftSideVal P := (leftValAt_eq_rightValAt_eq P i _).1

lemma rightValAt_eq_rightSideVal (P : SimplePoly) (i : Fin P.verts.length) :
    rightValAt P i = rightSideVal P := (leftValAt_eq_rightValAt_eq P i _).2

/-- Every simple polygon has at least one non-horizontal edge (`P.v k 1 ≠ P.v (P.next k) 1`). -/
lemma exists_nonhoriz_edge (P : SimplePoly) :
    ∃ k : Fin P.verts.length, P.v k 1 ≠ P.v (P.next k) 1 := by
  by_contra hall; push Not at hall
  -- All vertices share the same y-coordinate c := P.v 0 1!
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty :=
    ⟨⟨0, by have := P.len_ge; omega⟩, Finset.mem_univ _⟩
  let xs : Finset ℝ := Finset.univ.image (fun i => P.v i 0)
  obtain ⟨imax, _, himax⟩ := Finset.mem_image.mp (Finset.max'_mem xs (hne.image _))
  have hle_max : ∀ j, P.v j 0 ≤ P.v imax 0 := fun j => by
    rw [himax]; exact Finset.le_max' xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hy_next : P.v (P.next imax) 1 = P.v imax 1 := (hall imax).symm
  have hy_prev : P.v (P.prev imax) 1 = P.v imax 1 := by
    have := hall (P.prev imax); rwa [P.next_prev imax] at this
  have hx_next : P.v (P.next imax) 0 < P.v imax 0 := by
    rcases lt_or_eq_of_le (hle_max (P.next imax)) with hlt | heq
    · exact hlt
    · exfalso; apply P.v_ne_next imax
      ext c; fin_cases c
      · change P.v imax 0 = P.v (P.next imax) 0; linarith
      · change P.v imax 1 = P.v (P.next imax) 1; linarith
  have hx_prev : P.v (P.prev imax) 0 < P.v imax 0 := by
    rcases lt_or_eq_of_le (hle_max (P.prev imax)) with hlt | heq
    · exact hlt
    · exfalso; apply P.v_ne_prev imax
      ext c; fin_cases c
      · change P.v imax 0 = P.v (P.prev imax) 0; linarith
      · change P.v imax 1 = P.v (P.prev imax) 1; linarith
  -- Both dirVec imax (next imax) and dirVec imax (prev imax) equal (-1, 0)!
  have hdir_west : ∀ q : Plane, q 1 = P.v imax 1 → q 0 < P.v imax 0 →
      dirVec (P.v imax) q = !₂[-1, 0] := by
    intro q hqy hqx
    have hd : dist (P.v imax) q = P.v imax 0 - q 0 := by
      have hsq : dist (P.v imax) q ^ 2 = (P.v imax 0 - q 0) ^ 2 := by
        rw [plane_dist_sq, hqy]; ring
      nlinarith [dist_nonneg (x := P.v imax) (y := q)]
    ext c; fin_cases c
    · change dirVec (P.v imax) q 0 = (-1 : ℝ)
      simp only [dirVec, hd, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hne0 : P.v imax 0 - q 0 ≠ 0 := by linarith
      field_simp [hne0]; ring
    · change dirVec (P.v imax) q 1 = (0 : ℝ)
      simp only [dirVec, hd, hqy, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_self, mul_zero]
  exact P.dirVec_next_ne_prev imax
    ((hdir_west _ hy_next hx_next).trans (hdir_west _ hy_prev hx_prev).symm)

end Erdos1066.Lower5_19.PolygonalJordan

