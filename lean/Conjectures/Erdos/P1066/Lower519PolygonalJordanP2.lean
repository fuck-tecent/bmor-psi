import Conjectures.Erdos.P1066.Lower519CirclePack
import Mathlib.Topology.Connected.PathConnected
import Conjectures.Erdos.P1066.Lower519PolygonalJordanP1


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

set_option maxHeartbeats 600000 in
/-- **Opposite Sides Theorem (`rightSideVal P = !(leftSideVal P)`):**
Stepping horizontally across the midpoint of a single non-horizontal edge flips `inPoly P` once! -/
theorem rightSideVal_eq_not_leftSideVal (P : SimplePoly) :
    rightSideVal P = !(leftSideVal P) := by
  obtain ⟨k, hnonhor⟩ := exists_nonhoriz_edge P
  set a := P.v k
  set b := P.v (P.next k)
  set m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  set u := dirVec a b
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next k)
  have hu1_ne : u 1 ≠ 0 := by
    intro h
    have hd : dist a b ≠ 0 := ne_of_gt (dist_pos.mpr (P.v_ne_next k))
    have h1 : (b 1 - a 1) / dist a b = 0 := by
      simpa [u, dirVec, one_div, div_eq_inv_mul] using h
    exact hnonhor (sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hd)).symm
  -- 1. All other edges j ≠ k miss m, so crossesRay_flip_eq_vertFlip holds on B(m, δ_other)
  have hother : ∀ j : Fin P.verts.length, ∃ δ > 0, j ≠ k → ∀ x : Plane, dist x m < δ →
      xor (crossesRay (P.v j) (P.v (P.next j)) x) (crossesRay (P.v j) (P.v (P.next j)) m) =
      xor (vertFlip m x (P.v j)) (vertFlip m x (P.v (P.next j))) := by
    intro j
    by_cases hjk : j = k
    · exact ⟨1, zero_lt_one, fun h => False.elim (h hjk)⟩
    · obtain ⟨ε₁, hε₁, hclear⟩ := edge_interior_clearance P k (t₁ := 1/2) (t₂ := 1/2)
        (by norm_num) le_rfl (by norm_num)
      have hm_not : m ∉ closedSeg (P.v j) (P.v (P.next j)) := by
        have hmeq : m = (1 - (1 / 2 : ℝ)) • P.v k + (1 / 2 : ℝ) • P.v (P.next k) := by
          ext c; simp only [m, a, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hmeq]
        exact hclear (1/2) le_rfl le_rfl _ (by rw [dist_self]; exact hε₁) j hjk
      obtain ⟨δ, hδ, hspec⟩ := crossesRay_flip_eq_vertFlip hm_not
      exact ⟨δ, hδ, fun _ => hspec⟩
  choose δf hδpos hδspec using hother
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty := ⟨k, Finset.mem_univ k⟩
  let δs : Finset ℝ := Finset.univ.image δf
  set δ_other := δs.min' (hne.image δf)
  have hδ_other : 0 < δ_other := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem δs (hne.image δf))
    change 0 < δs.min' (hne.image δf)
    rw [← hj]; exact hδpos j
  -- Also connect m ± (ε, 0) to leftSideVal / rightSideVal via edge_interior_clearance!
  obtain ⟨ε_edge, hε_edge, hclear_edge⟩ := edge_interior_clearance P k (t₁ := 1/4) (t₂ := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δk, hδk, _, _, hclear_k⟩ := vertex_clearance P k
  set d := dist a b
  have hd : 0 < d := dist_pos.mpr (P.v_ne_next k)
  set θk := P.polyAngle k
  have hθk := P.polyAngle_mem_Ioo k
  set α := min (min (θk / 2) ((2 * Real.pi - θk) / 2)) (Real.pi / 4)
  have hα0 : 0 < α := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hα_le : α ≤ Real.pi / 2 := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  set r := min (δk / 4) (d / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨ε_tube, hε_tube, hclear_tube⟩ := edge_interior_clearance P k (t₁ := r / d) (t₂ := 1 / 2)
    (by positivity) (by rw [div_le_iff₀ hd]; have : r ≤ d / 4 := min_le_right _ _; linarith) (by norm_num)
  set ε := min (min (δ_other / 2) (min (ε_edge / 2) (ε_tube / 2)))
               (min (δk / 4) (r * Real.sin α / 2))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  -- 2. Direct parity comparison at mL = m - (ε, 0) and mR = m + (ε, 0) (SAME y-coordinate m 1!)
  set mL : Plane := m + !₂[-ε, 0]
  set mR : Plane := m + !₂[ε, 0]
  have hdistL : dist mL m < δ_other := by
    have hsq : dist mL m ^ 2 = ε ^ 2 := by rw [plane_dist_sq]; simp [mL]
    have heq : dist mL m = ε := by nlinarith [dist_nonneg (x := mL) (y := m)]
    have : ε ≤ δ_other / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hdistR : dist mR m < δ_other := by
    have hsq : dist mR m ^ 2 = ε ^ 2 := by rw [plane_dist_sq]; simp [mR]
    have heq : dist mR m = ε := by nlinarith [dist_nonneg (x := mR) (y := m)]
    have : ε ≤ δ_other / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  -- For EVERY j ≠ k: crossesRay e_j mL = crossesRay e_j mR (since mL 1 = mR 1 = m 1 => vertFlip = false!)
  have hother_eq : ∀ j : Fin P.verts.length, j ≠ k →
      crossesRay (P.v j) (P.v (P.next j)) mL = crossesRay (P.v j) (P.v (P.next j)) mR := by
    intro j hjk
    have hδj : δ_other ≤ δf j := Finset.min'_le δs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have h1 := hδspec j hjk mL (lt_of_lt_of_le hdistL hδj)
    have h2 := hδspec j hjk mR (lt_of_lt_of_le hdistR hδj)
    have hvfL : ∀ v, vertFlip m mL v = false := fun v => by unfold vertFlip; simp [mL]
    have hvfR : ∀ v, vertFlip m mR v = false := fun v => by unfold vertFlip; simp [mR]
    rw [hvfL, hvfL, Bool.xor_self] at h1
    rw [hvfR, hvfR, Bool.xor_self] at h2
    cases ha' : crossesRay (P.v j) (P.v (P.next j)) mL <;>
      cases hb' : crossesRay (P.v j) (P.v (P.next j)) mR <;>
      cases hc' : crossesRay (P.v j) (P.v (P.next j)) m <;> simp_all
  -- On edge k itself: crossesRay a b mL = true and crossesRay a b mR = false!
  have hy_between : (m 1 < a 1) ≠ (m 1 < b 1) := by
    have hm1 : m 1 = (a 1 + b 1) / 2 := by simp [m]; ring
    rw [hm1]
    rcases lt_or_gt_of_ne hnonhor with hlt | hgt
    · simp [show ¬ ((a 1 + b 1) / 2 < a 1) by linarith, show (a 1 + b 1) / 2 < b 1 by linarith]
    · simp [show (a 1 + b 1) / 2 < a 1 by linarith, show ¬ ((a 1 + b 1) / 2 < b 1) by linarith]
  have hx_int : a 0 + (m 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = m 0 := by
    have hm0 : m 0 = (a 0 + b 0) / 2 := by simp [m]; ring
    have hm1 : m 1 = (a 1 + b 1) / 2 := by simp [m]; ring
    rw [hm0, hm1]
    field_simp [sub_ne_zero.mpr (Ne.symm hnonhor)]; ring
  have hkL : crossesRay a b mL = true := by
    unfold crossesRay
    have hmL1 : mL 1 = m 1 := by simp [mL]
    have hmL0 : mL 0 = m 0 - ε := by simp [mL]; ring
    rw [hmL1, hmL0, hx_int]
    simp [hy_between, show m 0 - ε < m 0 by linarith]
  have hkR : crossesRay a b mR = false := by
    unfold crossesRay
    have hmR1 : mR 1 = m 1 := by simp [mR]
    have hmR0 : mR 0 = m 0 + ε := by simp [mR]
    rw [hmR1, hmR0, hx_int]
    simp [show ¬ (m 0 + ε < m 0) by linarith]
  -- Hence inPoly P mL = !(inPoly P mR)!
  have hflip : inPoly P mL = !(inPoly P mR) := by
    have hxor : xor (inPoly P mL) (inPoly P mR) = true := by
      unfold inPoly
      rw [foldl_xor_xor]
      rw [foldl_xor_congr _ _ (fun j => decide (j = k))]
      · -- Exactly one `j = k` in `List.finRange` gives `true`!
        have hcount : ∀ (l : List (Fin P.verts.length)), l.Nodup → k ∈ l →
            l.foldl (fun acc j => xor acc (decide (j = k))) false = true := by
          intro l hnd hmem
          induction l with
          | nil => simp at hmem
          | cons hd tl ih =>
            simp only [List.foldl_cons, Bool.false_xor]
            rw [foldl_xor_init]
            rcases List.mem_cons.mp hmem with rfl | htl
            · have hnot : k ∉ tl := (List.nodup_cons.mp hnd).1
              have hallf : ∀ j ∈ tl, decide (j = k) = false := fun j hj => by
                simp; intro heq; subst heq; exact hnot hj
              rw [foldl_xor_congr _ _ (fun _ => false) hallf]
              have hzero : ∀ (l' : List (Fin P.verts.length)), l'.foldl (fun acc _ => xor acc false) false = false := by
                intro l'; induction l' with
                | nil => rfl
                | cons _ _ ih' => exact ih'
              rw [hzero]; simp
            · have hne_hd : hd ≠ k := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ htl)
              rw [ih (List.nodup_cons.mp hnd).2 htl]
              simp [hne_hd]
        exact hcount _ (List.nodup_finRange _) (List.mem_finRange k)
      · intro j _
        by_cases hjk : j = k
        · subst hjk; simp [a, b] at hkL hkR; rw [hkL, hkR]; simp
        · rw [hother_eq j hjk, Bool.xor_self]; simp [hjk]
    cases h1 : inPoly P mL <;> cases h2 : inPoly P mR <;> simp_all
  -- 3. Connect mL and mR to leftValAt P k and rightValAt P k via the normal offset m ± ε' • rot90 u!
  -- Notice: cross2 u (!₂[±ε, 0]) = ∓ ε * u 1, so mL and mR lie on OPPOSITE sides of edge k,
  -- and the segment from m ± (ε, 0) to m ± (ε • rot90 u) stays inside B(m, ε) and on the SAME side of edge k!
  have hdiff_ab : b - a = d • u := dirVec_eq_smul (P.v_ne_next k)
  have connect_side : ∀ (sx : ℝ) (sn : ℝ), |sx| = ε → |sn| = ε →
      0 < (sx * (-(u 1))) * sn →
      inPoly P (m + !₂[sx, 0]) = if 0 < sn then leftValAt P k else rightValAt P k := by
    intro sx sn hsx hsn hsame_sign
    -- Step A: segment from m + (sx, 0) to m + sn • rot90 u stays inside B(m, ε_edge) and has constant sign of cross2 u (z - a)!
    have hseg1 : Disjoint (closedSeg (m + !₂[sx, 0]) (m + sn • rot90 u)) P.boundary := by
      rw [Set.disjoint_left]
      rintro z ⟨lam, hlam0, hlam1, rfl⟩ hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      by_cases hjk : j = k
      · rcases hjk with rfl
        obtain ⟨τ, _, _, hτ⟩ := hj
        have hcross := congrArg (fun p : Plane => cross2 u (p - a)) hτ
        have hLHS : cross2 u ((1 - lam) • (m + !₂[sx, 0]) + lam • (m + sn • rot90 u) - a) =
            (1 - lam) * (sx * (-(u 1))) + lam * sn := by
          have h1 : (1 - lam) • (m + !₂[sx, 0]) + lam • (m + sn • rot90 u) - a =
              (d / 2) • u + (1 - lam) • !₂[sx, 0] + lam • (sn • rot90 u) := by
            ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ab
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
            simp only [m, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            linarith
          rw [h1, cross2_add_right, cross2_add_right, cross2_smul_right, cross2_self,
            cross2_smul_right, cross2_smul_right, cross2_smul_right, cross2_self_rot90, hu]
          have hcx : cross2 u !₂[sx, 0] = sx * (-(u 1)) := by simp [cross2]; ring
          rw [hcx]; ring
        have hRHS : cross2 u ((1 - τ) • a + τ • b - a) = 0 := by
          have h1 : (1 - τ) • a + τ • b - a = (τ * d) • u := by
            ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ab
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have : τ * (b c - a c) = τ * d * u c := by rw [hc]; ring
            linarith
          rw [h1, cross2_smul_right, cross2_self, mul_zero]
        rw [hLHS, hRHS] at hcross
        rcases lt_or_gt_of_ne (show sn ≠ 0 by intro h; rw [h, abs_zero] at hsn; linarith) with hsn_neg | hsn_pos
        · have hsx_neg : sx * (-(u 1)) < 0 := by
            by_contra h; push Not at h
            have := mul_nonpos_of_nonneg_of_nonpos h (le_of_lt hsn_neg); linarith
          rcases eq_or_lt_of_le hlam0 with rfl | hlamp
          · linarith
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - lam by linarith) (le_of_lt hsx_neg)
            have h2 := mul_neg_of_pos_of_neg hlamp hsn_neg
            linarith
        · have hsx_pos : 0 < sx * (-(u 1)) := by
            by_contra h; push Not at h
            have := mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hsn_pos); linarith
          rcases eq_or_lt_of_le hlam0 with rfl | hlamp
          · linarith
          · have h1 := mul_nonneg (show 0 ≤ 1 - lam by linarith) (le_of_lt hsx_pos)
            have h2 := mul_pos hlamp hsn_pos
            linarith
      · have hz_dist : dist ((1 - lam) • (m + !₂[sx, 0]) + lam • (m + sn • rot90 u))
            ((1 - (1 / 2 : ℝ)) • P.v k + (1 / 2 : ℝ) • P.v (P.next k)) < ε_edge := by
          have hm_eq : (1 - (1 / 2 : ℝ)) • P.v k + (1 / 2 : ℝ) • P.v (P.next k) = m := by
            ext c; simp only [m, a, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hm_eq]
          have hsub : (1 - lam) • (m + !₂[sx, 0]) + lam • (m + sn • rot90 u) - m =
              (1 - lam) • !₂[sx, 0] + lam • (sn • rot90 u) := by
            ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [dist_eq_norm, hsub]
          have hn1 : ‖(1 - lam) • (!₂[sx, 0] : Plane)‖ = (1 - lam) * ε := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            have hnorm : ‖(!₂[sx, 0] : Plane)‖ = ε := by
              apply sq_eq_imp_eq (norm_nonneg _) (le_of_lt hε)
              have hsq := plane_dist_sq (!₂[sx, 0]) 0
              rw [dist_zero_right] at hsq
              have h2 : sx ^ 2 = ε ^ 2 := by rw [← sq_abs sx, hsx]
              simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hsq
              linarith
            rw [hnorm]
          have hn2 : ‖lam • (sn • rot90 u)‖ = lam * ε := by
            rw [norm_smul, Real.norm_of_nonneg hlam0, norm_smul, Real.norm_eq_abs, hsn]
            have hnorm : ‖rot90 u‖ = 1 := by
              apply sq_eq_imp_eq (norm_nonneg _) zero_le_one
              have hsq := plane_dist_sq (rot90 u) 0
              rw [dist_zero_right] at hsq
              simp only [PiLp.zero_apply, sub_zero] at hsq
              linarith [rot90_unit hu]
            rw [hnorm, mul_one]
          have htri := norm_add_le ((1 - lam) • (!₂[sx, 0] : Plane)) (lam • (sn • rot90 u))
          have hε_lt : ε < ε_edge := by
            have : ε ≤ ε_edge / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            linarith
          linarith
        exact hclear_edge (1/2) (by norm_num) (by norm_num) _ hz_dist j hjk hj
    -- Step B: segment from m + sn • rot90 u to a + r • u + sn • rot90 u stays inside B(seg, ε_tube)!
    have hseg2 : Disjoint (closedSeg (m + sn • rot90 u) (a + r • u + sn • rot90 u)) P.boundary := by
      rw [Set.disjoint_left]
      rintro z ⟨lam, hlam0, hlam1, rfl⟩ hz
      set t := (1 - lam) * (1 / 2) + lam * (r / d)
      have hrd_le : r / d ≤ 1 / 2 := by
        rw [div_le_iff₀ hd]; have : r ≤ d / 4 := min_le_right _ _; linarith
      have ht1 : r / d ≤ t := by
        dsimp only [t]
        have := mul_le_mul_of_nonneg_left hrd_le (show 0 ≤ 1 - lam by linarith)
        linarith
      have ht2 : t ≤ 1 / 2 := by
        dsimp only [t]
        have := mul_le_mul_of_nonneg_left hrd_le hlam0
        linarith
      have hbase_eq : (1 - lam) • (m + sn • rot90 u) + lam • (a + r • u + sn • rot90 u) =
          ((1 - t) • a + t • b) + sn • rot90 u := by
        ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ab
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
        simp only [m, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hd' : d ≠ 0 := ne_of_gt hd
        have hru : r * u c = (r / d) * (b c - a c) := by rw [hc]; field_simp [hd']
        rw [hru]; ring
      rw [hbase_eq] at hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      by_cases hjk : j = k
      · rcases hjk with rfl
        obtain ⟨τ, _, _, hτ⟩ := hj
        have hcross := congrArg (fun p : Plane => cross2 u (p - a)) hτ
        have hLHS : cross2 u (((1 - t) • a + t • b) + sn • rot90 u - a) = sn := by
          have h1 : ((1 - t) • a + t • b) + sn • rot90 u - a = (t * d) • u + sn • rot90 u := by
            ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ab
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have : t * (b c - a c) = t * d * u c := by rw [hc]; ring
            linarith
          rw [h1, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self,
            cross2_self_rot90, hu]; ring
        have hRHS : cross2 u ((1 - τ) • a + τ • b - a) = 0 := by
          have h1 : (1 - τ) • a + τ • b - a = (τ * d) • u := by
            ext c; have hc := congrArg (fun p : Plane => p c) hdiff_ab
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have : τ * (b c - a c) = τ * d * u c := by rw [hc]; ring
            linarith
          rw [h1, cross2_smul_right, cross2_self, mul_zero]
        rw [hLHS, hRHS] at hcross; rw [hcross, abs_zero] at hsn; linarith
      · have hdist : dist (((1 - t) • a + t • b) + sn • rot90 u) ((1 - t) • a + t • b) < ε_tube := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hsn]
          have hn1 : ‖rot90 u‖ = 1 := by
            apply sq_eq_imp_eq (norm_nonneg _) zero_le_one
            have hsq := plane_dist_sq (rot90 u) 0; rw [dist_zero_right] at hsq
            simp only [PiLp.zero_apply, sub_zero] at hsq; linarith [rot90_unit hu]
          rw [hn1, mul_one]
          have : ε ≤ ε_tube / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          linarith
        exact hclear_tube t ht1 ht2 _ hdist j hjk hj
    rw [inPoly_segment_inv P hseg1, inPoly_segment_inv P hseg2]
    -- Step C: a + r • u + sn • rot90 u is in leftValAt P k (if sn > 0) or rightValAt P k (if sn < 0)!
    have hε_bound : ε < r * Real.sin α := by
      have : ε ≤ r * Real.sin α / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    have hdk_sq : dist (a + r • u + sn • rot90 u) a ^ 2 = r ^ 2 + ε ^ 2 := by
      rw [plane_dist_sq]
      have hsn2 : sn ^ 2 = ε ^ 2 := by rw [← sq_abs sn, hsn]
      simp only [rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (r ^ 2 + sn ^ 2) * hu + hsn2
    have hrk : r ≤ δk / 4 := min_le_left _ _
    have hεk : ε ≤ δk / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hdk_b := sq_eq_sum_lt dist_nonneg hr hε hrk hεk hdk_sq
    have hdk_pos : 0 < dist (a + r • u + sn • rot90 u) a := hdk_b.1
    have hdk_lt : dist (a + r • u + sn • rot90 u) a < δk := hdk_b.2
    have hne_pt : a ≠ a + r • u + sn • rot90 u := fun h => by rw [← h, dist_self] at hdk_pos; linarith
    set wk := dirVec a (a + r • u + sn • rot90 u)
    have hwk_u : wk 0 ^ 2 + wk 1 ^ 2 = 1 := dirVec_unit hne_pt
    have hpt : a + r • u + sn • rot90 u = a + dist (a + r • u + sn • rot90 u) a • wk := by
      have := dirVec_eq_smul hne_pt; rw [dist_comm] at this
      ext c; have hc := congrArg (fun p : Plane => p c) this
      simp only [wk, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc ⊢; linarith
    have hα_θk : α < θk := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have hα_θk' : α < 2 * Real.pi - θk := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    split_ifs with hsn_pos
    · have hsn_eq : sn = ε := by rwa [abs_of_pos hsn_pos] at hsn
      have hwk_eq : wk = dirVec 0 (r • u + ε • rot90 u) := by
        subst hsn_eq
        have hsub : (a + r • u + ε • rot90 u) - a = r • u + ε • rot90 u := by ext c; simp; ring
        have hd' : dist a (a + r • u + ε • rot90 u) = dist (0 : Plane) (r • u + ε • rot90 u) := by
          rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
        simp only [wk, dirVec, hsub, hd', sub_zero]
      have hang := ccwAngle_tiny_left_lt hu hr hε hα0 hα_le hε_bound
      rw [← hwk_eq] at hang
      rw [hpt]
      exact inPoly_eq_leftValAt P k hδk hclear_k hwk_u hdk_pos hdk_lt ⟨hang.1, lt_trans hang.2 hα_θk⟩
    · have hsn_neg : sn < 0 := lt_of_le_of_ne (not_lt.mp hsn_pos) (fun h => by rw [h, abs_zero] at hsn; linarith)
      have hsn_eq : sn = -ε := by rw [abs_of_neg hsn_neg] at hsn; linarith
      have hwk_eq : wk = dirVec 0 (r • u - ε • rot90 u) := by
        subst hsn_eq
        have hsub : (a + r • u + (-ε) • rot90 u) - a = r • u - ε • rot90 u := by ext c; simp; ring
        have hd' : dist a (a + r • u + (-ε) • rot90 u) = dist (0 : Plane) (r • u - ε • rot90 u) := by
          rw [dist_comm, dist_eq_norm, hsub, dist_comm, dist_eq_norm, sub_zero]
        simp only [wk, dirVec, hsub, hd', sub_zero]
      have hang := ccwAngle_tiny_right_gt hu hr hε hα0 hα_le hε_bound
      rw [← hwk_eq] at hang
      rw [hpt]
      exact inPoly_eq_rightValAt P k hδk hclear_k hwk_u hdk_pos hdk_lt (by linarith)
  rw [← leftValAt_eq_leftSideVal P k, ← rightValAt_eq_rightSideVal P k]
  rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
  · have hmu : 0 < -(u 1) := by linarith
    have hL := connect_side (-ε) (-ε) (by rw [abs_neg, abs_of_pos hε]) (by rw [abs_neg, abs_of_pos hε])
      (by have heq : (-ε) * (-(u 1)) * (-ε) = (ε * ε) * (-(u 1)) := by ring
          rw [heq]; positivity)
    have hR := connect_side ε ε (abs_of_pos hε) (abs_of_pos hε)
      (by have heq : ε * (-(u 1)) * ε = (ε * ε) * (-(u 1)) := by ring
          rw [heq]; positivity)
    rw [ite_eq_right (by linarith)] at hL
    rw [ite_eq_left hε] at hR
    rw [← hL, ← hR]; exact hflip
  · have hL := connect_side (-ε) ε (by rw [abs_neg, abs_of_pos hε]) (abs_of_pos hε)
      (by have heq : (-ε) * (-(u 1)) * ε = (ε * ε) * u 1 := by ring
          rw [heq]; positivity)
    have hR := connect_side ε (-ε) (abs_of_pos hε) (by rw [abs_neg, abs_of_pos hε])
      (by have heq : ε * (-(u 1)) * (-ε) = (ε * ε) * u 1 := by ring
          rw [heq]; positivity)
    rw [ite_eq_left hε] at hL
    rw [ite_eq_right (by linarith)] at hR
    rw [← hL, ← hR]
    cases h1 : inPoly P mL <;> cases h2 : inPoly P mR <;> rw [h1, h2] at hflip <;> simp at hflip ⊢

/-- Lexicographic order on `Plane`: `p <ₗ q` iff `p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)`. -/
def lexLt (p q : Plane) : Prop := p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

lemma exists_lexMin (P : SimplePoly) :
    ∃ i0 : Fin P.verts.length, ∀ j : Fin P.verts.length, j ≠ i0 → lexLt (P.v i0) (P.v j) := by
  have hne : (Finset.univ : Finset (Fin P.verts.length)).Nonempty :=
    ⟨⟨0, by have := P.len_ge; omega⟩, Finset.mem_univ _⟩
  let xs : Finset ℝ := Finset.univ.image (fun i => P.v i 0)
  set xmin := xs.min' (hne.image _)
  let Sx : Finset (Fin P.verts.length) := Finset.univ.filter (fun i => P.v i 0 = xmin)
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem xs (hne.image _))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ys : Finset ℝ := Sx.image (fun i => P.v i 1)
  obtain ⟨i0, hi0_Sx, hi0_y⟩ := Finset.mem_image.mp (Finset.min'_mem ys (hSx_ne.image _))
  have hi0_x : P.v i0 0 = xmin := (Finset.mem_filter.mp hi0_Sx).2
  refine ⟨i0, fun j hne_j => ?_⟩
  have hle_x : xmin ≤ P.v j 0 := Finset.min'_le xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rcases lt_or_eq_of_le hle_x with hlt | heq
  · left; linarith
  · right
    have hj_Sx : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩
    have hle_y : P.v i0 1 ≤ P.v j 1 := by
      rw [hi0_y]; exact Finset.min'_le ys _ (Finset.mem_image_of_mem _ hj_Sx)
    rcases lt_or_eq_of_le hle_y with hlt_y | heq_y
    · exact ⟨by linarith, hlt_y⟩
    · exfalso; apply hne_j; apply P.v_inj
      ext c; fin_cases c
      · change P.v j 0 = P.v i0 0; linarith
      · change P.v j 1 = P.v i0 1; linarith

/-- **Lex-Min Orientation Characterization:**
At the lexicographically minimum vertex `i0` of any simple polygon `P`:
1. `P.polyAngle i0 ≠ Real.pi` (a lex-min vertex is NEVER collinear!);
2. `leftSideVal P = true ↔ P.polyAngle i0 < Real.pi`! -/
theorem lexMin_angle_ne_pi_and_leftSideVal (P : SimplePoly) {i0 : Fin P.verts.length}
    (hlex : ∀ j : Fin P.verts.length, j ≠ i0 → lexLt (P.v i0) (P.v j)) :
    P.polyAngle i0 ≠ Real.pi ∧ (leftSideVal P = true ↔ P.polyAngle i0 < Real.pi) := by
  set uout := dirVec (P.v i0) (P.v (P.next i0))
  set uin := dirVec (P.v i0) (P.v (P.prev i0))
  have hout : uout 0 ^ 2 + uout 1 ^ 2 = 1 := dirVec_unit (P.v_ne_next i0)
  have hin : uin 0 ^ 2 + uin 1 ^ 2 = 1 := dirVec_unit (P.v_ne_prev i0)
  have hright_half : ∀ {j : Fin P.verts.length}, j ≠ i0 →
      let w := dirVec (P.v i0) (P.v j)
      0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1) := by
    intro j hne w
    have hd : 0 < dist (P.v i0) (P.v j) := dist_pos.mpr (fun h => hne (P.v_inj h).symm)
    rcases hlex j hne with hx | ⟨hx, hy⟩
    · left; simp only [w, dirVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; positivity
    · right; constructor
      · simp only [w, dirVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx, sub_self, mul_zero]
      · simp only [w, dirVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; positivity
  have hout_rh := hright_half (P.next_ne i0)
  have hin_rh := hright_half (P.prev_ne i0)
  have hne_pi : P.polyAngle i0 ≠ Real.pi := by
    intro hpi
    have hneg : uin = -uout := (ccwAngle_eq_pi_iff hout hin).mp hpi
    have h0 : uin 0 = -uout 0 := by rw [hneg]; simp
    have h1 : uin 1 = -uout 1 := by rw [hneg]; simp
    rcases hout_rh with ho | ⟨ho0, ho1⟩ <;> rcases hin_rh with hi | ⟨hi0, hi1⟩ <;> linarith
  -- Unit West vector wW = (-1, 0) has unitAngle wW = π!
  set wW : Plane := !₂[-1, 0]
  have hwW_u : wW 0 ^ 2 + wW 1 ^ 2 = 1 := by simp [wW]
  have hwW_ang : unitAngle wW = Real.pi := by
    unfold unitAngle; simp [wW]
  -- Unit angle of any vector in the right half-plane `0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1)` lies in [0, π/2] ∪ (3π/2, 2π)!
  have ang_rh : ∀ {w : Plane}, w 0 ^ 2 + w 1 ^ 2 = 1 → (0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1)) →
      unitAngle w ≤ Real.pi / 2 ∨ 3 * Real.pi / 2 < unitAngle w := by
    intro w hwu hrh
    have hcos := cos_unitAngle hwu
    have hsin := sin_unitAngle hwu
    have hwb := unitAngle_mem_Ico hwu
    rcases hrh with hx | ⟨hx0, hy⟩
    · by_contra h; push Not at h
      rcases le_or_gt (unitAngle w) Real.pi with hle | hgt
      · have := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt h.1) (by linarith [Real.pi_pos]); linarith
      · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi - unitAngle w)
          (by linarith) (by linarith [Real.pi_pos])
        rw [Real.cos_two_pi_sub] at this; linarith
    · left
      have h1 : unitAngle w = Real.pi / 2 := by
        unfold unitAngle; rw [ite_eq_left (le_of_lt hy), hx0, Real.arccos_zero]
      linarith
  have hout_ang := ang_rh hout hout_rh
  have hin_ang := ang_rh hin hin_rh
  -- Therefore: wW lies strictly in RIGHT sector of i0 iff polyAngle i0 < π, and strictly in LEFT sector iff π < polyAngle i0!
  have hwW_sector : (P.polyAngle i0 < Real.pi → P.polyAngle i0 < ccwAngle uout wW) ∧
                    (Real.pi < P.polyAngle i0 → 0 < ccwAngle uout wW ∧ ccwAngle uout wW < P.polyAngle i0) := by
    have hpi := Real.pi_pos
    have hout_b := unitAngle_mem_Ico hout
    have hin_b := unitAngle_mem_Ico hin
    have hθ_def : P.polyAngle i0 = ccwAngle uout uin := rfl
    rw [hθ_def]; unfold ccwAngle; rw [hwW_ang]
    rcases hout_ang with ho1 | ho2 <;> rcases hin_ang with hi1 | hi2
    · constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (constructor <;> linarith) | linarith
    · constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (constructor <;> linarith) | linarith
    · constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (constructor <;> linarith) | linarith
    · constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (constructor <;> linarith) | linarith
  -- Now evaluate inPoly P at P.v i0 + (δ/2) • wW = false by inPoly_far_west!
  obtain ⟨δ, hδ, _, _, hclear⟩ := vertex_clearance P i0
  have hwest_false : inPoly P (P.v i0 + (δ / 2) • wW) = false := by
    apply inPoly_far_west P
    intro j
    have hx_pt : (P.v i0 + (δ / 2) • wW) 0 = P.v i0 0 - δ / 2 := by simp [wW]; ring
    rw [hx_pt]
    by_cases hji : j = i0
    · subst hji; linarith
    · rcases hlex j hji with hlt | ⟨heq, _⟩ <;> linarith
  refine ⟨hne_pi, ?_⟩
  rcases lt_or_gt_of_ne hne_pi with hlt | hgt
  · have hright := inPoly_eq_rightValAt P i0 hδ hclear hwW_u (r := δ / 2) (by positivity) (by linarith)
      (hwW_sector.1 hlt)
    rw [rightValAt_eq_rightSideVal, rightSideVal_eq_not_leftSideVal] at hright
    rw [hwest_false] at hright
    have hL : leftSideVal P = true := by
      cases h : leftSideVal P
      · rw [h] at hright; simp at hright
      · rfl
    simp [hL, hlt]
  · have hleft := inPoly_eq_leftValAt P i0 hδ hclear hwW_u (r := δ / 2) (by positivity) (by linarith)
      (hwW_sector.2 hgt)
    rw [leftValAt_eq_leftSideVal] at hleft
    rw [hwest_false] at hleft
    have hL : leftSideVal P = false := hleft.symm
    simp [hL, show ¬ (P.polyAngle i0 < Real.pi) by linarith]

end Erdos1066.Lower5_19.PolygonalJordan

