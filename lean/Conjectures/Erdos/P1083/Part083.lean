import Mathlib
import Conjectures.Erdos.P1083.Part080

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.MotionLocal
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem aux1222_propagate_polynomial_to_pair_flat (X Y : Finset (E 3))
    (G : Finset (Motion 3)) (M : Motion 3 → Flat 6 3)
    (hmodel : ∀ g ∈ G, MotionFlatModel g (matchPoints X Y g) (M g))
    (hdistinct : ∀ x ∈ X, ∀ y ∈ Y, ∀ g ∈ G, ∀ g' ∈ G,
      g x = y → g' x = y → g ≠ g' →
        pairFlatSet x y ∩ (M g).1 ≠ pairFlatSet x y ∩ (M g').1)
    (f : Poly 6) (hf : ∀ g ∈ G, onPolynomial f (M g))
    (I : Finset (Motion 3)) (hIsub : I ⊆ G) (x : E 3) (hx : x ∈ X)
    (y : E 3) (hy : y ∈ Y) (hIxy : ∀ g ∈ I, g x = y)
    (hIdeg : f.totalDegree < I.card) :
    ∀ z ∈ pairFlatSet x y, evalR f z = 0 := by
  classical
  obtain ⟨F, hF, _⟩ := pair_flat_geometry x y
  have hPlaneExist (g : ↥I) :
      ∃ H : Flat 6 2, (H.1 : Set (E 6)) = pairFlatSet x y ∩ (M g.1).1 := by
    have hgG : g.1 ∈ G := hIsub g.2
    have hgxy : g.1 x = y := hIxy g.1 g.2
    have hmatch : x ∈ matchPoints X Y g.1 := by
      simp [matchPoints, hx, hy, hgxy]
    obtain ⟨H, hH⟩ := aux1222_motion_pair_intersection_is_flat g.1 (matchPoints X Y g.1)
      (M g.1) (hmodel g.1 hgG) x hmatch
    refine ⟨H, ?_⟩
    simpa [hgxy] using hH
  let planeOf : ↥I → Flat 6 2 := fun g => Classical.choose (hPlaneExist g)
  have hplaneOf (g : ↥I) :
      (planeOf g).1 = pairFlatSet x y ∩ (M g.1).1 := Classical.choose_spec (hPlaneExist g)
  have hinj : Function.Injective planeOf := by
    intro g g' hgg'
    have hset : pairFlatSet x y ∩ (M g.1).1 = pairFlatSet x y ∩ (M g'.1).1 := by
      calc
        pairFlatSet x y ∩ (M g.1).1 = (planeOf g).1 := (hplaneOf g).symm
        _ = (planeOf g').1 := congrArg (fun H : Flat 6 2 => (H.1 : Set (E 6))) hgg'
        _ = pairFlatSet x y ∩ (M g'.1).1 := hplaneOf g'
    have hgG : g.1 ∈ G := hIsub g.2
    have hg'G : g'.1 ∈ G := hIsub g'.2
    have hgxy := hIxy g.1 g.2
    have hg'xy := hIxy g'.1 g'.2
    have hne : g.1 = g'.1 := by
      by_contra hne
      exact (hdistinct x hx y hy g.1 hgG g'.1 hg'G hgxy hg'xy hne) hset
    exact Subtype.ext hne
  let P : Finset (Flat 6 2) := Finset.univ.image planeOf
  have hPcard : P.card = I.card := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hP : ∀ H ∈ P, H.1 ≤ F.1 ∧ onPolynomial f H := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨g, hg, rfl⟩
    have hgG : g.1 ∈ G := hIsub g.2
    constructor
    · intro z hz
      change z ∈ ((planeOf g).1 : Set (E 6)) at hz
      rw [hplaneOf g] at hz
      change z ∈ (F.1 : Set (E 6))
      rw [hF]
      exact (Set.mem_inter_iff z _ _).mp hz |>.1
    · intro z hz
      change z ∈ ((planeOf g).1 : Set (E 6)) at hz
      rw [hplaneOf g] at hz
      exact hf g.1 hgG z ((Set.mem_inter_iff z _ _).mp hz).2
  have hdeg : f.totalDegree < P.card := by rw [hPcard]; exact hIdeg
  have hvan : onPolynomial f F := polynomial_many_hyperplanes 6 2 F P f hP hdeg
  intro z hz
  apply hvan z
  change z ∈ (F.1 : Set (E 6))
  rw [hF]
  exact hz
theorem aux1222_flat_interpolation_choose_bound (D T : ℕ) (hD : 10 ≤ D)
    (hT : 10000 * T < D ^ 3) :
    T * Nat.choose (D + 3) 3 < Nat.choose (D + 6) 6 := by
  have hDpow : 720 ≤ D ^ 3 := by
    have h : (10 : ℕ) ^ 3 ≤ D ^ 3 := by gcongr
    norm_num at h
    omega
  have hchooseUpper : Nat.choose (D + 3) 3 ≤ 8 * D ^ 3 := by
    calc
      Nat.choose (D + 3) 3 ≤ (D + 3) ^ 3 := Nat.choose_le_pow _ _
      _ ≤ (2 * D) ^ 3 := by gcongr <;> omega
      _ = 8 * D ^ 3 := by ring
  have hchooseLower : (D + 1 : ℚ) ^ 6 / 720 ≤ (Nat.choose (D + 6) 6 : ℚ) := by
    have h := Nat.pow_le_choose (α := ℚ) 6 (D + 6)
    have hsub : D + 6 + 1 - 6 = D + 1 := by omega
    norm_num [hsub, Nat.factorial_succ] at h
    exact h
  have hgap : (10000 * T + 1) * D ^ 3 ≤ D ^ 6 := by
    calc
      (10000 * T + 1) * D ^ 3 ≤ D ^ 3 * D ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hT)
      _ = D ^ 6 := by ring
  have hdivmul : (8 * T * D ^ 3 + 1) * 720 ≤ D ^ 6 := by
    nlinarith [hgap, hDpow]
  have hquot : ((8 * T * D ^ 3 + 1 : ℕ) : ℚ) ≤ (D : ℚ) ^ 6 / 720 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 720)]
    exact_mod_cast hdivmul
  have hDmono : (D : ℚ) ^ 6 / 720 ≤ (D + 1 : ℚ) ^ 6 / 720 := by
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 720)]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 6
  have hquot' : 8 * T * D ^ 3 + 1 ≤ Nat.choose (D + 6) 6 := by
    exact_mod_cast (hquot.trans (hDmono.trans hchooseLower))
  calc
    T * Nat.choose (D + 3) 3 ≤ T * (8 * D ^ 3) := Nat.mul_le_mul_left _ hchooseUpper
    _ < 8 * T * D ^ 3 + 1 := by
      have heq : T * (8 * D ^ 3) = 8 * T * D ^ 3 := by ring
      rw [heq]
      omega
    _ ≤ Nat.choose (D + 6) 6 := hquot'
def aux1222_motionIncidenceFiber (X Y : Finset (E 3)) (g : Motion 3) :
    Finset (Motion 3 × (E 3 × E 3)) :=
  (matchPoints X Y g).image fun x => (g, (x, g x))
def aux1222_motionIncidenceEdges (X Y : Finset (E 3)) (G : Finset (Motion 3)) :
    Finset (Motion 3 × (E 3 × E 3)) :=
  G.biUnion (aux1222_motionIncidenceFiber X Y)
theorem aux1222_motionIncidenceEdges_card (X Y : Finset (E 3)) (G : Finset (Motion 3)) :
    (aux1222_motionIncidenceEdges X Y G).card = ∑ g ∈ G, (matchPoints X Y g).card := by
  classical
  have hdisj : (G : Set (Motion 3)).PairwiseDisjoint (aux1222_motionIncidenceFiber X Y) := by
    intro g hg g' hg' hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp he' with ⟨x', hx', hEq⟩
    exact hne (congrArg Prod.fst hEq).symm
  rw [aux1222_motionIncidenceEdges, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro g hg
  rw [aux1222_motionIncidenceFiber, Finset.card_image_of_injective _ ?_]
  intro x x' hEq
  exact congrArg (fun e : Motion 3 × (E 3 × E 3) => e.2.1) hEq
theorem aux1222_motionIncidenceEdges_endpoints (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (e : Motion 3 × (E 3 × E 3)) (he : e ∈ aux1222_motionIncidenceEdges X Y G) :
    e.1 ∈ G ∧ e.2 ∈ X.product Y := by
  classical
  rcases Finset.mem_biUnion.mp he with ⟨g, hg, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
  have hx' : x ∈ X ∧ g x ∈ Y := by simpa [matchPoints] using hx
  exact ⟨hg, Finset.mem_product.mpr ⟨hx'.1, hx'.2⟩⟩
theorem aux1222_motionIncidenceEdges_repr (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (e : Motion 3 × (E 3 × E 3)) :
    e ∈ aux1222_motionIncidenceEdges X Y G ↔
      ∃ g ∈ G, ∃ x ∈ matchPoints X Y g, e = (g, (x, g x)) := by
  classical
  simp [aux1222_motionIncidenceEdges, aux1222_motionIncidenceFiber, Finset.mem_biUnion, Finset.mem_image, eq_comm]
noncomputable def aux1222_lineFlatOfDistinct (p q : E 3) (hpq : p ≠ q) : Line 3 := by
  let L : AffineSubspace ℝ (E 3) := line[ℝ, p, q]
  refine ⟨L, ?_, ?_⟩
  · exact ⟨p, by simpa [L] using left_mem_affineSpan_pair ℝ p q⟩
  · have hdir : L.direction = Submodule.span ℝ {(q - p : E 3)} := by
      change (line[ℝ, p, q]).direction = _
      rw [direction_affineSpan]
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p ({q} : Set (E 3)))]
      simp [vsub_eq_sub]
    rw [hdir]
    exact finrank_span_singleton (sub_ne_zero.mpr hpq.symm)
theorem aux1222_exists_line_containing_of_collinear {S : Finset (E 3)}
    (hcard : 2 ≤ S.card) (hcol : Collinear ℝ (S : Set (E 3))) :
    ∃ l : Line 3, ∀ x ∈ S, x ∈ l.1 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  refine ⟨aux1222_lineFlatOfDistinct p q hpq, ?_⟩
  intro z hz
  change z ∈ line[ℝ, p, q]
  rw [hcol.affineSpan_eq_of_ne (by simpa using hp) (by simpa using hq) hpq]
  exact mem_affineSpan ℝ (Finset.mem_coe.mpr hz)
theorem aux1222_matches_noncollinear_of_line_cap (X Y : Finset (E 3)) (g : Motion 3)
    (η ℓ : ℝ) (hη : η < 1) (hℓ : 0 < ℓ)
    (hcount : ℓ ≤ (matchCount X Y g : ℝ))
    (hcard : 2 ≤ (matchPoints X Y g).card)
    (hline : nonLineType η ℓ X Y g) :
    ¬ Collinear ℝ (matchPoints X Y g : Set (E 3)) := by
  intro hcol
  obtain ⟨l, hl⟩ := aux1222_exists_line_containing_of_collinear hcard hcol
  have hpoints : pointsOn (matchPoints X Y g) l = matchPoints X Y g := by
    ext x
    simp only [pointsOn, Finset.mem_filter]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, hl x hx⟩
  have hbad := hline l
  rw [hpoints] at hbad
  have hcardReal : ℓ ≤ ((matchPoints X Y g).card : ℝ) := by
    exact_mod_cast hcount
  have hηell : η * ℓ < ℓ := by
    calc
      η * ℓ < 1 * ℓ := mul_lt_mul_of_pos_right hη hℓ
      _ = ℓ := by ring
  exact (not_lt_of_ge hcardReal) (hbad.trans hηell)
theorem aux1222_matchPoints_trans_image (X Y : Finset (E 3)) (g Q : Motion 3) :
    matchPoints X (Y.image Q) (g.trans Q) = matchPoints X Y g := by
  classical
  ext x
  simp only [matchPoints, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, y, hy, hEq⟩
    have hEq' : Q y = Q (g x) := by simpa using hEq
    have hyEq : y = g x := Q.injective hEq'
    exact ⟨hx, hyEq ▸ hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    exact ⟨g x, hy, by simp⟩
noncomputable def aux1222_orientationFlip : Motion 3 :=
  (LinearIsometryEquiv.neg ℝ (E := E 3)).toAffineIsometryEquiv
theorem aux1222_orientationFlip_det :
    LinearMap.det aux1222_orientationFlip.toAffineEquiv.linear.toLinearMap = -1 := by
  have hlin : aux1222_orientationFlip.toAffineEquiv.linear.toLinearMap =
      (-1 : ℝ) • (LinearMap.id : E 3 →ₗ[ℝ] E 3) := by
    apply LinearMap.ext
    intro x
    change -x = (-1 : ℝ) • x
    simp
  rw [hlin, LinearMap.det_smul, LinearMap.det_id]
  norm_num [E]
theorem aux1222_motion_det_eq_one_or_neg_one (g : Motion 3) :
    LinearMap.det g.toAffineEquiv.linear.toLinearMap = 1 ∨
      LinearMap.det g.toAffineEquiv.linear.toLinearMap = -1 := by
  have hnorm := g.linearIsometryEquiv.toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_eq_abs_det] at hnorm
  have hlin : g.toAffineEquiv.linear.toLinearMap =
      g.linearIsometryEquiv.toLinearIsometry.toLinearMap := by
    ext x
    rfl
  have habs : |LinearMap.det g.toAffineEquiv.linear.toLinearMap| = |(1 : ℝ)| := by
    rw [hlin]
    simpa using hnorm
  rcases abs_eq_abs.mp habs with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)
theorem aux1222_reverseMotion_trans_orientationFlip (g : Motion 3)
    (hg : LinearMap.det g.toAffineEquiv.linear.toLinearMap = 1) :
    reverseMotion (g.trans aux1222_orientationFlip) := by
  change LinearMap.det
    (aux1222_orientationFlip.toAffineEquiv.linear.toLinearMap.comp g.toAffineEquiv.linear.toLinearMap) = -1
  rw [LinearMap.det_comp, aux1222_orientationFlip_det, hg]
  norm_num
theorem aux1222_reverseMotion_trans_rotation (g : Motion 3) (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap = 1) (hg : reverseMotion g) :
    reverseMotion (g.trans R.toAffineIsometryEquiv) := by
  change LinearMap.det
    (R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap.comp
      g.toAffineEquiv.linear.toLinearMap) = -1
  rw [LinearMap.det_comp]
  have hRlin : R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap =
      R.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  have hR' : LinearMap.det R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap = 1 := by
    rw [hRlin]
    exact hR
  rw [hR', hg]
  ring
theorem aux1222_rpow_three_halves_eq_sqrt_cube (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
  simpa using Real.rpow_div_two_eq_sqrt (3 : ℝ) hx
theorem aux1222_degree_threshold_absorbs (ε C m ℓ : ℝ) (hm : 1 ≤ m)
    (hε : 0 < ε) (hℓ : C * m ^ ((2 : ℝ) / 3) ≤ ℓ) (hC : 1 ≤ C)
    (hCε : 10000 < ε * C ^ ((3 : ℝ) / 2)) :
    10000 * m / Real.sqrt ℓ < ε * ℓ := by
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hℓpos : 0 < ℓ := by
    have hm23 : 0 < m ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hmpos _
    exact lt_of_lt_of_le (mul_pos hCpos hm23) hℓ
  have hsqrtpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓpos
  have hsqrtCpos : 0 < Real.sqrt C := Real.sqrt_pos.2 hCpos
  have hsqrtsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_of_lt hCpos)
  have hrootC : 1 ≤ Real.sqrt C := by nlinarith [hsqrtsqC]
  have hCpow : C ≤ C ^ ((3 : ℝ) / 2) := by
    rw [aux1222_rpow_three_halves_eq_sqrt_cube C (le_of_lt hCpos)]
    calc
      C = C * 1 := by ring
      _ ≤ C * Real.sqrt C := mul_le_mul_of_nonneg_left hrootC (le_of_lt hCpos)
      _ = Real.sqrt C ^ 3 := by
        calc
          C * Real.sqrt C = Real.sqrt C ^ 2 * Real.sqrt C := by rw [hsqrtsqC]
          _ = Real.sqrt C ^ 3 := by ring
  have hmpow : (m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = m := by
    rw [← Real.rpow_mul (le_of_lt hmpos)]
    norm_num
  have hlarge : 10000 * m < ε * ℓ ^ ((3 : ℝ) / 2) := by
    have hbaseNonneg : 0 ≤ C * m ^ ((2 : ℝ) / 3) := by positivity
    have hbase := Real.rpow_le_rpow hbaseNonneg hℓ (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
    rw [Real.mul_rpow (le_of_lt hCpos)
      (Real.rpow_nonneg (le_of_lt hmpos) ((2 : ℝ) / 3)), hmpow] at hbase
    have hcoeff : 10000 * m < ε * (C ^ ((3 : ℝ) / 2) * m) := by
      calc
        10000 * m < (ε * C ^ ((3 : ℝ) / 2)) * m := mul_lt_mul_of_pos_right hCε hmpos
        _ = ε * (C ^ ((3 : ℝ) / 2) * m) := by ring
    have hscaled : ε * (C ^ ((3 : ℝ) / 2) * m) ≤ ε * (ℓ ^ ((3 : ℝ) / 2)) := by
      exact mul_le_mul_of_nonneg_left hbase (le_of_lt hε)
    exact lt_of_lt_of_le hcoeff hscaled
  have hpow := aux1222_rpow_three_halves_eq_sqrt_cube ℓ (le_of_lt hℓpos)
  have hsqrtsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (le_of_lt hℓpos)
  have hsqrtcube : Real.sqrt ℓ ^ 3 = ℓ * Real.sqrt ℓ := by
    calc
      Real.sqrt ℓ ^ 3 = Real.sqrt ℓ ^ 2 * Real.sqrt ℓ := by ring
      _ = ℓ * Real.sqrt ℓ := by rw [hsqrtsq]
  apply (div_lt_iff₀ hsqrtpos).2
  rw [hpow] at hlarge
  rw [hsqrtcube] at hlarge
  simpa [mul_assoc] using hlarge
set_option maxHeartbeats 1000000 in
theorem aux1222_general_motion_bound_reversing
    (η₁ η₂ ε C : ℝ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hrel : η₁ ≤ η₂ / 100) (hη₂lt : η₂ < 1) (hε : 0 < ε)
    (hC4 : 4 ≤ C) (hCε : 10000 < ε * C ^ ((3 : ℝ) / 2))
    (hdual : ∀ (g : Motion 3) (S : Finset (E 3)) (F : Flat 6 3)
      (f : Poly 6) (ℓ : ℝ),
      0 < ℓ → ℓ / 4 ≤ (S.card : ℝ) → (S.card : ℝ) < 2 * ℓ →
      (∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁ * ℓ) →
      (∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂ * ℓ) →
      MotionFlatModel g S F → (f.totalDegree : ℝ) < ε * ℓ → onPolynomial f F →
      (∀ x ∈ S, ∀ z ∈ pairFlatSet x (g x), evalR f z = 0) →
      ∀ i : Fin 6, onPolynomial (MvPolynomial.pderiv i f) F)
    (X Y : Finset (E 3)) (m ℓ : ℝ) (hm : 1 ≤ m)
    (hXm : (X.card : ℝ) ≤ m) (hYm : (Y.card : ℝ) ≤ m)
    (hℓ : C * m ^ ((2 : ℝ) / 3) ≤ ℓ)
    (G : Finset (Motion 3))
    (hGrev : ∀ g ∈ G, reverseMotion g)
    (hGbucket : ∀ g ∈ G, g ∈ motionBucket X Y ℓ)
    (hGline : ∀ g ∈ G, nonLineType η₁ ℓ X Y g)
    (hGplanar : ∀ g ∈ G, ¬ planarType η₂ ℓ X Y g) :
    (G.card : ℝ) ≤ (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by
  classical
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hCpos : 0 < C := by linarith
  have hℓpos : 0 < ℓ := by
    have hmPow : 0 < m ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hmpos _
    exact lt_of_lt_of_le (mul_pos hCpos hmPow) hℓ
  by_contra hnot
  have htarget : (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) < (G.card : ℝ) :=
    lt_of_not_ge hnot
  let r : ℝ := m / Real.sqrt ℓ
  let q : ℝ := (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2)
  have hq : q < (G.card : ℝ) := htarget
  have hqeq : q = (100000 : ℝ) * r ^ 3 := by
    dsimp [q]
    rw [aux1222_rpow_three_halves_eq_sqrt_cube ℓ (le_of_lt hℓpos)]
    dsimp [r]
    field_simp [Real.sqrt_pos.2 hℓpos]
  have hqnonneg : 0 ≤ q := le_of_lt (by dsimp [q, r]; positivity)
  let T : ℕ := Nat.floor q + 1
  have hfloorLE : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hqnonneg
  have hfloorLT : Nat.floor q < G.card := by
    by_contra h
    have hge : G.card ≤ Nat.floor q := Nat.le_of_not_gt h
    have hge' : (G.card : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast hge
    exact not_lt_of_ge (le_trans hge' hfloorLE) hq
  have hTle : T ≤ G.card := by dsimp [T]; omega
  obtain ⟨G₀, hG₀sub, hG₀card⟩ := Finset.exists_subset_card_eq hTle
  have hTpos : 0 < T := by dsimp [T]; omega
  have hG₀ne : G₀.Nonempty := Finset.card_pos.mp (by omega)
  have hmpow : 1 ≤ m ^ ((2 : ℝ) / 3) := Real.one_le_rpow hm (by norm_num)
  have hℓge4 : 4 ≤ ℓ := by
    calc
      4 ≤ C := hC4
      _ = C * 1 := by ring
      _ ≤ C * m ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hmpow hCpos.le
      _ ≤ ℓ := hℓ
  have hℓleM : ℓ ≤ m := by
    obtain ⟨g, hg⟩ := hG₀ne
    rcases hGbucket g (hG₀sub hg) with ⟨hcount, _⟩
    have hmatchLE : matchCount X Y g ≤ X.card := by
      dsimp [matchCount, matchPoints]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hmatchReal : (matchCount X Y g : ℝ) ≤ m :=
      (Nat.cast_le.mpr hmatchLE).trans hXm
    exact hcount.trans hmatchReal
  have hsqrtpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓpos
  have hsqrtsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓpos.le
  have hrootle : Real.sqrt ℓ ≤ ℓ := by
    rw [Real.sqrt_eq_rpow]
    have h := Real.rpow_le_rpow_of_exponent_le (x := ℓ)
      (by linarith [hℓge4]) (y := (1 : ℝ) / 2) (z := 1) (by norm_num)
    simpa using h
  have hrge1 : 1 ≤ m / Real.sqrt ℓ := by
    apply (le_div_iff₀ hsqrtpos).2
    simpa only [one_mul] using hrootle.trans hℓleM
  have hrpos : 0 < m / Real.sqrt ℓ := div_pos hmpos hsqrtpos
  have hnpos : 1 ≤ Nat.floor (m / Real.sqrt ℓ) := by
    have hfloor := Nat.floor_mono hrge1
    simpa using hfloor
  have hrle2n : m / Real.sqrt ℓ ≤ 2 * (Nat.floor (m / Real.sqrt ℓ) : ℝ) := by
    have hfloor : m / Real.sqrt ℓ < (Nat.floor (m / Real.sqrt ℓ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hnreal : (1 : ℝ) ≤ Nat.floor (m / Real.sqrt ℓ) := by exact_mod_cast hnpos
    nlinarith [hnreal]
  have hTreal : (T : ℝ) ≤ 16 * (100000 : ℝ) *
      (Nat.floor (m / Real.sqrt ℓ) : ℝ) ^ 3 := by
    have hfloor : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hqnonneg
    have hqone : 1 ≤ q := by
      rw [hqeq]
      have hrpow : 1 ≤ r ^ 3 := by
        calc
          1 = 1 ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hrge1 3
      nlinarith [hrpow]
    have hTq : (T : ℝ) ≤ 2 * q := by
      dsimp [T]
      push_cast
      linarith
    calc
      (T : ℝ) ≤ 2 * q := hTq
      _ = 2 * (100000 : ℝ) * (m / Real.sqrt ℓ) ^ 3 := by
        rw [hqeq]
        dsimp [r]
        ring
      _ ≤ 2 * (100000 : ℝ) * (2 * (Nat.floor (m / Real.sqrt ℓ) : ℝ)) ^ 3 := by
        gcongr
      _ = 16 * (100000 : ℝ) * (Nat.floor (m / Real.sqrt ℓ) : ℝ) ^ 3 := by ring
  have hTnat : T ≤ 16 * 100000 * (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := by
    exact_mod_cast hTreal
  let D : ℕ := 10000 * Nat.floor (m / Real.sqrt ℓ)
  have hDlarge : 10 ≤ D := by dsimp [D]; omega
  have hTinterp : 10000 * T < D ^ 3 := by
    have hn3 : 1 ≤ (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := by
      have hpos : 0 < (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := pow_pos (by omega) _
      omega
    have hT' : 10000 * T ≤ 16000000000 * (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := by
      calc
        10000 * T ≤ 10000 * (16 * 100000 * (Nat.floor (m / Real.sqrt ℓ)) ^ 3) :=
          Nat.mul_le_mul_left _ hTnat
        _ = 16000000000 * (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := by ring
    have hDcube : D ^ 3 = 1000000000000 * (Nat.floor (m / Real.sqrt ℓ)) ^ 3 := by
      dsimp [D]
      ring
    rw [hDcube]
    nlinarith [hT', hn3]
  have hDdegree : (D : ℝ) < ε * ℓ := by
    have hDle : (D : ℝ) ≤ 10000 * m / Real.sqrt ℓ := by
      dsimp [D]
      push_cast
      calc
        10000 * (Nat.floor (m / Real.sqrt ℓ) : ℝ) ≤
            10000 * (m / Real.sqrt ℓ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt hrpos)) (by norm_num)
        _ = 10000 * m / Real.sqrt ℓ := by ring
    have hC1 : 1 ≤ C := by linarith
    have hsmall := aux1222_degree_threshold_absorbs ε C m ℓ hm hε hℓ hC1 hCε
    exact lt_of_le_of_lt hDle hsmall
  have hη₁lt : η₁ < 1 := by nlinarith [hrel, hη₂lt]
  obtain ⟨R, hRdet, hRgeneric⟩ :=
    spatial_generic_rotation X Y G₀ (fun g hg => hGrev g (hG₀sub hg))
  let rot : Motion 3 → Motion 3 := fun g => g.trans R.toAffineIsometryEquiv
  let Grot : Finset (Motion 3) := G₀.image rot
  have hrotinj : Function.Injective rot := by
    intro g g' hgg'
    apply AffineIsometryEquiv.ext
    intro x
    have h := congrArg (fun u : Motion 3 => u x) hgg'
    apply R.toAffineIsometryEquiv.injective
    simpa [rot] using h
  have hGrotcard : Grot.card = T := by
    dsimp [Grot]
    rw [Finset.card_image_of_injective _ hrotinj, hG₀card]
  have hrotData : ∀ g ∈ G₀,
      reverseMotion (rot g) ∧ Module.finrank ℝ (axis (rot g)) = 1 ∧
        axisAvoidsTriples (rot g) (matchPoints X (Y.image R) (rot g)) := by
    intro g hg
    have hrev := aux1222_reverseMotion_trans_rotation g R hRdet (hGrev g (hG₀sub hg))
    have hgeom := hRgeneric g hg
    have hgeom' : Module.finrank ℝ (axis (rot g)) = 1 ∧
        axisAvoidsTriples (rot g) (matchPoints X (Y.image R) (rot g)) := by
      simpa [rot] using hgeom
    exact ⟨hrev, hgeom'.1, hgeom'.2⟩
  have hGrotData : ∀ g ∈ Grot,
      reverseMotion g ∧ Module.finrank ℝ (axis g) = 1 ∧
        axisAvoidsTriples g (matchPoints X (Y.image R) g) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hrotData g₀ hg₀
  obtain ⟨M, hMinj, hMmodel, hMdistinct⟩ :=
    normalized_motion_flats X (Y.image R) Grot hGrotData
  have hmatchEq (g : Motion 3) :
      matchPoints X (Y.image R) (rot g) = matchPoints X Y g := by
    exact aux1222_matchPoints_trans_image X Y g R.toAffineIsometryEquiv
  have hcountEq (g : Motion 3) :
      matchCount X (Y.image R) (rot g) = matchCount X Y g := by
    change (matchPoints X (Y.image R) (rot g)).card = (matchPoints X Y g).card
    rw [hmatchEq g]
  have hrotBucket : ∀ g ∈ G₀, rot g ∈ motionBucket X (Y.image R) ℓ := by
    intro g hg
    change ℓ ≤ (matchCount X (Y.image R) (rot g) : ℝ) ∧
      (matchCount X (Y.image R) (rot g) : ℝ) < 2 * ℓ
    rw [hcountEq g]
    exact hGbucket g (hG₀sub hg)
  have hrotLine : ∀ g ∈ G₀, nonLineType η₁ ℓ X (Y.image R) (rot g) := by
    intro g hg
    intro l
    change ((pointsOn (matchPoints X (Y.image R) (rot g)) l).card : ℝ) < η₁ * ℓ
    rw [hmatchEq g]
    exact hGline g (hG₀sub hg) l
  have hrotPlanar : ∀ g ∈ G₀, ¬ planarType η₂ ℓ X (Y.image R) (rot g) := by
    intro g hg
    intro hplanar
    rcases hplanar with ⟨H, hH⟩
    apply hGplanar g (hG₀sub hg)
    refine ⟨H, ?_⟩
    rw [hmatchEq g] at hH
    exact hH
  have hGrotBucket : ∀ g ∈ Grot, g ∈ motionBucket X (Y.image R) ℓ := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hrotBucket g₀ hg₀
  have hGrotLine : ∀ g ∈ Grot, nonLineType η₁ ℓ X (Y.image R) g := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hrotLine g₀ hg₀
  have hGrotPlanar : ∀ g ∈ Grot, ¬ planarType η₂ ℓ X (Y.image R) g := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hrotPlanar g₀ hg₀
  let B : Finset (E 3 × E 3) := X.product (Y.image R)
  let edges := aux1222_motionIncidenceEdges X (Y.image R) Grot
  have hYimage : (Y.image R).card = Y.card :=
    Finset.card_image_of_injective _ R.injective
  have hBcard : (B.card : ℝ) ≤ m ^ 2 := by
    calc
      (B.card : ℝ) = (X.card : ℝ) * ((Y.image R).card : ℝ) := by simp [B]
      _ = (X.card : ℝ) * (Y.card : ℝ) := by rw [hYimage]
      _ ≤ m * m := mul_le_mul hXm hYm (Nat.cast_nonneg _) (le_of_lt hmpos)
      _ = m ^ 2 := by ring
  have hEndpoints : ∀ e ∈ edges, e.1 ∈ Grot ∧ e.2 ∈ B := by
    intro e he
    exact aux1222_motionIncidenceEdges_endpoints X (Y.image R) Grot e he
  have hEdgesCard : (edges.card : ℝ) =
      ∑ g ∈ Grot, (matchCount X (Y.image R) g : ℝ) := by
    change ((aux1222_motionIncidenceEdges X (Y.image R) Grot).card : ℝ) = _
    rw [aux1222_motionIncidenceEdges_card]
    norm_cast
  have hEdgesLower : (T : ℝ) * ℓ ≤ (edges.card : ℝ) := by
    rw [hEdgesCard]
    calc
      (T : ℝ) * ℓ = (Grot.card : ℝ) * ℓ := by rw [hGrotcard]
      _ = ∑ g ∈ Grot, ℓ := by simp
      _ ≤ ∑ g ∈ Grot, (matchCount X (Y.image R) g : ℝ) := by
        apply Finset.sum_le_sum
        intro g hg
        exact (hGrotBucket g hg).1
  have hEdgesPos : 0 < edges.card := by
    have hpos : 0 < (edges.card : ℝ) := by
      exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hTpos) hℓpos) hEdgesLower
    exact_mod_cast hpos
  have hEdgesNonempty : edges.Nonempty := Finset.card_pos.mp hEdgesPos
  have hBpos : 0 < (B.card : ℝ) := by
    obtain ⟨e, he⟩ := hEdgesNonempty
    have hEnd := hEndpoints e he
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e.2, hEnd.2⟩)
  obtain ⟨E', hE'sub, hE'ne, hprune⟩ :=
    bipartite_pruning Grot B edges hEdgesNonempty hEndpoints
  have hpruneMotion (e : Motion 3 × (E 3 × E 3)) (he : e ∈ E') :
      ℓ / 4 ≤ ((E'.filter (fun z => z.1 = e.1)).card : ℝ) := by
    have hdeg := (hprune e he).1
    have hratio : ℓ / 4 ≤ (edges.card : ℝ) / (4 * (Grot.card : ℝ)) := by
      have hGrotcardR : (Grot.card : ℝ) = T := by exact_mod_cast hGrotcard
      rw [hGrotcardR]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4)
        (by positivity : (0 : ℝ) < 4 * (T : ℝ))).2
      calc
        ℓ * (4 * (T : ℝ)) = 4 * ((T : ℝ) * ℓ) := by ring
        _ ≤ 4 * (edges.card : ℝ) := mul_le_mul_of_nonneg_left hEdgesLower (by norm_num)
        _ = (edges.card : ℝ) * 4 := by ring
    exact hratio.trans (by simpa using hdeg)
  letI : DecidableEq (E 3 × E 3) := Classical.decEq _
  have hprunePair (ab : Motion 3 × (E 3 × E 3)) (hab : ab ∈ E') :
      (T : ℝ) * ℓ / (4 * m ^ 2) ≤
        ((E'.filter (fun e => e.2 = ab.2)).card : ℝ) := by
    have hdeg := (hprune ab hab).2
    have hratio : (T : ℝ) * ℓ / (4 * m ^ 2) ≤
        (edges.card : ℝ) / (4 * (B.card : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * m ^ 2)
        (by positivity : (0 : ℝ) < 4 * (B.card : ℝ))).2
      have hmul : (T : ℝ) * ℓ * (B.card : ℝ) ≤
          (edges.card : ℝ) * m ^ 2 := by
        exact le_trans (mul_le_mul_of_nonneg_left hBcard (by positivity))
          (mul_le_mul_of_nonneg_right hEdgesLower (by positivity))
      calc
        (T : ℝ) * ℓ * (4 * (B.card : ℝ)) =
            4 * ((T : ℝ) * ℓ * (B.card : ℝ)) := by ring
        _ ≤ 4 * ((edges.card : ℝ) * m ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = (edges.card : ℝ) * (4 * m ^ 2) := by ring
    have hdeg' : (edges.card : ℝ) / (4 * (B.card : ℝ)) ≤
        ((E'.filter (fun e => e.2 = ab.2)).card : ℝ) := by
      exact hdeg
    exact hratio.trans hdeg'
  have hEdgeEval (e : Motion 3 × (E 3 × E 3)) (he : e ∈ edges) :
      e.2.2 = e.1 e.2.1 := by
    rcases (aux1222_motionIncidenceEdges_repr X (Y.image R) Grot e).mp he with
      ⟨g, hg, x, hx, rfl⟩
    rfl
  let G' : Finset (Motion 3) := E'.image Prod.fst
  have hG'sub : G' ⊆ Grot := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
    exact (hEndpoints e (hE'sub he)).1
  have hG'ne : G'.Nonempty := by
    rcases hE'ne with ⟨e, he⟩
    exact ⟨e.1, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  have hG'card : G'.card ≤ T := by
    calc
      G'.card ≤ Grot.card := Finset.card_le_card hG'sub
      _ = T := hGrotcard
  have hM'inj : Set.InjOn M (G' : Set (Motion 3)) := by
    intro g hg g' hg' hgg'
    exact hMinj (hG'sub hg) (hG'sub hg') hgg'
  let H : Finset (Flat 6 3) := G'.image M
  have hHcard : H.card = G'.card := by
    dsimp [H]
    exact Finset.card_image_of_injOn hM'inj
  have hHsize : H.card * Nat.choose (D + 3) 3 < Nat.choose (D + 6) 6 := by
    calc
      H.card * Nat.choose (D + 3) 3 = G'.card * Nat.choose (D + 3) 3 := by
        rw [hHcard]
      _ ≤ T * Nat.choose (D + 3) 3 := Nat.mul_le_mul_right _ hG'card
      _ < Nat.choose (D + 6) 6 := aux1222_flat_interpolation_choose_bound D T hDlarge hTinterp
  obtain ⟨f, hfnz, hfdegree, hfH⟩ := flat_interpolation 6 3 D H hHsize
  have hfG' : ∀ g ∈ G', onPolynomial f (M g) := by
    intro g hg
    apply hfH
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  have hqgt : q < (T : ℝ) := by
    dsimp [T]
    exact_mod_cast Nat.lt_floor_add_one q
  have hqr : q * ℓ / (4 * m ^ 2) = 25000 * r := by
    rw [hqeq]
    dsimp [r]
    field_simp [hsqrtpos.ne', hmpos.ne']
    rw [hsqrtsq]
    ring
  have hqratio : q * ℓ / (4 * m ^ 2) < (T : ℝ) * ℓ / (4 * m ^ 2) := by
    have hden : 0 < 4 * m ^ 2 := by positivity
    apply (div_lt_div_iff₀ hden hden).2
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hqgt hℓpos) hden
  have hDle' : (D : ℝ) ≤ 10000 * m / Real.sqrt ℓ := by
    dsimp [D]
    push_cast
    calc
      10000 * (Nat.floor (m / Real.sqrt ℓ) : ℝ) ≤
          10000 * (m / Real.sqrt ℓ) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt hrpos)) (by norm_num)
      _ = 10000 * m / Real.sqrt ℓ := by ring
  have hDler : (D : ℝ) ≤ 10000 * r := by
    dsimp [r]
    calc
      (D : ℝ) ≤ 10000 * m / Real.sqrt ℓ := hDle'
      _ = 10000 * (m / Real.sqrt ℓ) := by ring
  have hthreshold : (D : ℝ) < (T : ℝ) * ℓ / (4 * m ^ 2) := by
    calc
      (D : ℝ) ≤ 10000 * r := hDler
      _ < q * ℓ / (4 * m ^ 2) := by rw [hqr]; nlinarith [hrpos]
      _ < (T : ℝ) * ℓ / (4 * m ^ 2) := hqratio
  have hpairVanishing (p : Poly 6) (hpdeg : p.totalDegree ≤ D)
      (hp : ∀ g ∈ G', onPolynomial p (M g))
      (ab : Motion 3 × (E 3 × E 3)) (hab : ab ∈ E') :
      ∀ z ∈ pairFlatSet ab.2.1 ab.2.2, evalR p z = 0 := by
    let F := E'.filter (fun e : Motion 3 × (E 3 × E 3) => e.2 = ab.2)
    let I : Finset (Motion 3) := F.image Prod.fst
    have hIcard : I.card = F.card := by
      dsimp [I, F]
      apply Finset.card_image_of_injOn
      intro e he e' he' hefst
      apply Prod.ext
      · exact hefst
      · exact (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm
    have hIdegReal : (D : ℝ) < (I.card : ℝ) := by
      have hIbound := hprunePair ab hab
      have hIbound' : (T : ℝ) * ℓ / (4 * m ^ 2) ≤ (I.card : ℝ) := by
        dsimp [I, F]
        rw [hIcard]
        exact hIbound
      exact lt_of_lt_of_le hthreshold hIbound'
    have hIdeg : D < I.card := by exact_mod_cast hIdegReal
    have hIdegP : p.totalDegree < I.card := lt_of_le_of_lt hpdeg hIdeg
    have hIsub : I ⊆ G' := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
      exact Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
    have hIxy : ∀ g ∈ I, g ab.2.1 = ab.2.2 := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
      have heE : e ∈ edges := hE'sub (Finset.mem_filter.mp he).1
      have hepair := (Finset.mem_filter.mp he).2
      have hx : e.2.1 = ab.2.1 := congrArg Prod.fst hepair
      have hy : e.2.2 = ab.2.2 := congrArg Prod.snd hepair
      rw [← hx]
      exact (hEdgeEval e heE).symm.trans hy
    have habmem := hEndpoints ab (hE'sub hab)
    have habprod : ab.2.1 ∈ X ∧ ab.2.2 ∈ Y.image R :=
      Finset.mem_product.mp habmem.2
    exact aux1222_propagate_polynomial_to_pair_flat X (Y.image R) G' M
      (fun g hg => hMmodel g (hG'sub hg))
      (fun x hx y hy g hg g' hg' hgy hg'y hne =>
        hMdistinct x hx y hy g (hG'sub hg) g' (hG'sub hg') hgy hg'y hne)
      p hp I hIsub ab.2.1 habprod.1 ab.2.2 habprod.2 hIxy hIdegP
  let Sg : Motion 3 → Finset (E 3) := fun g =>
    (E'.filter (fun e : Motion 3 × (E 3 × E 3) => e.1 = g)).image
      (fun e => e.2.1)
  have hEdgeMatch (e : Motion 3 × (E 3 × E 3)) (he : e ∈ edges) :
      e.2.1 ∈ matchPoints X (Y.image R) e.1 := by
    rcases (aux1222_motionIncidenceEdges_repr X (Y.image R) Grot e).mp he with
      ⟨g, hg, x, hx, heq⟩
    rw [heq]
    exact hx
  have hSgsub (g : Motion 3) : Sg g ⊆ matchPoints X (Y.image R) g := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    have heE : e ∈ edges := hE'sub (Finset.mem_filter.mp he).1
    have hmatch := hEdgeMatch e heE
    simpa [(Finset.mem_filter.mp he).2] using hmatch
  have hSgcard (e : Motion 3 × (E 3 × E 3)) (he : e ∈ E') :
      (Sg e.1).card = (E'.filter (fun z => z.1 = e.1)).card := by
    dsimp [Sg]
    apply Finset.card_image_of_injOn
    intro e₁ he₁ e₂ he₂ heX
    have hfst : e₁.1 = e₂.1 := by
      exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
    have he₁E : e₁ ∈ edges := hE'sub (Finset.mem_filter.mp he₁).1
    have he₂E : e₂ ∈ edges := hE'sub (Finset.mem_filter.mp he₂).1
    apply Prod.ext
    · exact hfst
    · apply Prod.ext
      · exact heX
      · calc
          e₁.2.2 = e₁.1 e₁.2.1 := hEdgeEval e₁ he₁E
          _ = e₂.1 e₂.2.1 := congrArg₂ (fun g x => g x) hfst heX
          _ = e₂.2.2 := (hEdgeEval e₂ he₂E).symm
  have hSgLower (g : Motion 3) (hg : g ∈ G') :
      ℓ / 4 ≤ ((Sg g).card : ℝ) := by
    rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
    rw [hSgcard e he]
    exact hpruneMotion e he
  have hSgUpper (g : Motion 3) (hg : g ∈ G') :
      ((Sg g).card : ℝ) < 2 * ℓ := by
    have hcard := Finset.card_le_card (hSgsub g)
    calc
      ((Sg g).card : ℝ) ≤ ((matchPoints X (Y.image R) g).card : ℝ) := Nat.cast_le.mpr hcard
      _ < 2 * ℓ := by simpa [matchCount] using (hGrotBucket g (hG'sub hg)).2
  have hSgLine (g : Motion 3) (hg : g ∈ G') (l : Line 3) :
      ((pointsOn (Sg g) l).card : ℝ) < η₁ * ℓ := by
    have hsubset : pointsOn (Sg g) l ⊆ pointsOn (matchPoints X (Y.image R) g) l := by
      intro x hx
      change x ∈ (Sg g).filter (fun x => x ∈ l.1) at hx
      change x ∈ (matchPoints X (Y.image R) g).filter (fun x => x ∈ l.1)
      exact Finset.mem_filter.mpr
        ⟨hSgsub g (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans_lt
      (hGrotLine g (hG'sub hg) l)
  have hSgPlane (g : Motion 3) (hg : g ∈ G') (P : Plane 3) :
      ((pointsOn (Sg g) P).card : ℝ) < η₂ * ℓ := by
    have hsubset : pointsOn (Sg g) P ⊆ pointsOn (matchPoints X (Y.image R) g) P := by
      intro x hx
      change x ∈ (Sg g).filter (fun x => x ∈ P.1) at hx
      change x ∈ (matchPoints X (Y.image R) g).filter (fun x => x ∈ P.1)
      exact Finset.mem_filter.mpr
        ⟨hSgsub g (Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2⟩
    have hfull : ((pointsOn (matchPoints X (Y.image R) g) P).card : ℝ) < η₂ * ℓ := by
      have hnot := hGrotPlanar g (hG'sub hg)
      simp only [planarType, not_exists] at hnot
      exact lt_of_not_ge (hnot P)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans_lt hfull
  have hstable : ∀ p : Poly 6, p.totalDegree ≤ D →
      (∀ h ∈ H, onPolynomial p h) →
      ∀ i : Fin 6, ∀ h ∈ H, onPolynomial (MvPolynomial.pderiv i p) h := by
    intro p hpdeg hpH i h hh
    rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
    have hg' : e.1 ∈ G' := Finset.mem_image.mpr ⟨e, he, rfl⟩
    have hpG' : ∀ g ∈ G', onPolynomial p (M g) := by
      intro g hg
      apply hpH
      exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
    have hmodelSg : MotionFlatModel e.1 (Sg e.1) (M e.1) :=
      aux1222_motionFlatModel_subset (hSgsub e.1) (hMmodel e.1 (hG'sub hg'))
    have hpM : onPolynomial p (M e.1) := hpG' e.1 hg'
    have hpdegReal : (p.totalDegree : ℝ) < ε * ℓ := by
      exact lt_of_le_of_lt (by exact_mod_cast hpdeg) hDdegree
    have hpairs : ∀ x ∈ Sg e.1, ∀ z ∈ pairFlatSet x (e.1 x), evalR p z = 0 := by
      intro x hx z hz
      rcases Finset.mem_image.mp hx with ⟨edge, hedge, rfl⟩
      have hedgeE : edge ∈ edges := hE'sub (Finset.mem_filter.mp hedge).1
      have hxy : edge.2.2 = e.1 edge.2.1 := by
        calc
          edge.2.2 = edge.1 edge.2.1 := hEdgeEval edge hedgeE
          _ = e.1 edge.2.1 := by rw [(Finset.mem_filter.mp hedge).2]
      have hvan := hpairVanishing p hpdeg hpG' edge (Finset.mem_filter.mp hedge).1
      rw [← hxy] at hz
      exact hvan z hz
    have hderivs := hdual e.1 (Sg e.1) (M e.1) p ℓ hℓpos
      (hSgLower e.1 hg') (hSgUpper e.1 hg')
      (hSgLine e.1 hg') (hSgPlane e.1 hg') hmodelSg hpdegReal hpM hpairs
    exact hderivs i
  have hHne : H.Nonempty := by
    rcases hG'ne with ⟨g, hg⟩
    exact ⟨M g, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
  have hzero := derivative_descent 6 3 D H hHne hstable f hfdegree hfH
  exact hfnz hzero
theorem general_motion_bound : ∃ η₁ η₂ C K : ℝ,
    0 < η₁ ∧ 0 < η₂ ∧ η₁ ≤ η₂ / 100 ∧ η₂ < 1 ∧ 0 < C ∧ 0 < K ∧
    ∀ (X Y : Finset (E 3)) (m ℓ : ℝ), 1 ≤ m → (X.card : ℝ) ≤ m →
      (Y.card : ℝ) ≤ m → C * m ^ ((2 : ℝ) / 3) ≤ ℓ →
      FiniteCardBound {g : Motion 3 | g ∈ motionBucket X Y ℓ ∧
        nonLineType η₁ ℓ X Y g ∧ ¬ planarType η₂ ℓ X Y g}
        (K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨η₁, η₂, ε, hη₁, hη₂, hε, hrel, hη₂lt, hdual⟩ :=
    dual_arrangement_derivatives
  let C : ℝ := 4 + 10001 / ε
  let K : ℝ := 200000
  have hC4 : 4 ≤ C := by
    dsimp [C]
    have hratio : 0 < 10001 / ε := div_pos (by norm_num) hε
    linarith
  have hCpos : 0 < C := by linarith [hC4]
  have hC1 : 1 ≤ C := by linarith [hC4]
  have hCε : 10000 < ε * C ^ ((3 : ℝ) / 2) := by
    have hCmono : C ≤ C ^ ((3 : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le (x := C) hC1
        (y := 1) (z := (3 : ℝ) / 2) (by norm_num)
      simpa only [Real.rpow_one] using hpow
    have hlinear : 10000 < ε * C := by
      dsimp [C]
      field_simp [hε.ne']
      nlinarith
    calc
      10000 < ε * C := hlinear
      _ ≤ ε * C ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hCmono hε.le
  have hKpos : 0 < K := by norm_num [K]
  refine ⟨η₁, η₂, C, K, hη₁, hη₂, hrel, hη₂lt, hCpos, hKpos, ?_⟩
  intro X Y m ℓ hm hXm hYm hℓ
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hmpow : 1 ≤ m ^ ((2 : ℝ) / 3) := Real.one_le_rpow hm (by norm_num)
  have hℓge4 : 4 ≤ ℓ := by
    calc
      4 ≤ C := hC4
      _ = C * 1 := by ring
      _ ≤ C * m ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hmpow hCpos.le
      _ ≤ ℓ := hℓ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓge4
  have hη₁lt : η₁ < 1 := by nlinarith [hrel, hη₂lt]
  let A : Set (Motion 3) := {g | g ∈ motionBucket X Y ℓ ∧
    nonLineType η₁ ℓ X Y g ∧ ¬ planarType η₂ ℓ X Y g}
  have hAfinite : A.Finite := by
    apply (spatial_motions_finite X Y).subset
    intro g hg
    change g ∈ motionBucket X Y ℓ ∧ nonLineType η₁ ℓ X Y g ∧
      ¬ planarType η₂ ℓ X Y g at hg
    rcases hg with ⟨hb, hline, _⟩
    change ℓ ≤ (matchCount X Y g : ℝ) ∧ _ at hb
    have hcount2 : (2 : ℝ) ≤ (matchCount X Y g : ℝ) := by
      exact le_trans (by linarith) hb.1
    have hmatchReal : (2 : ℝ) ≤ ((matchPoints X Y g).card : ℝ) := by
      simpa [matchCount] using hcount2
    have hmatchcard : 2 ≤ (matchPoints X Y g).card := by exact_mod_cast hmatchReal
    exact aux1222_matches_noncollinear_of_line_cap X Y g η₁ ℓ hη₁lt hℓpos hb.1
      hmatchcard hline
  let GA : Finset (Motion 3) := hAfinite.toFinset
  have hGAmem (g : Motion 3) : g ∈ GA ↔ g ∈ A := by
    dsimp [GA]
    exact hAfinite.mem_toFinset
  let Gminus : Finset (Motion 3) := GA.filter reverseMotion
  let Gplus : Finset (Motion 3) := GA.filter
    (fun g => LinearMap.det g.toAffineEquiv.linear.toLinearMap = 1)
  have hGminusRev : ∀ g ∈ Gminus, reverseMotion g := by
    intro g hg
    exact (Finset.mem_filter.mp hg).2
  have hGminusBucket : ∀ g ∈ Gminus, g ∈ motionBucket X Y ℓ := by
    intro g hg
    have hga := (hGAmem g).mp (Finset.mem_filter.mp hg).1
    change g ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    exact hga.1
  have hGminusLine : ∀ g ∈ Gminus, nonLineType η₁ ℓ X Y g := by
    intro g hg
    have hga := (hGAmem g).mp (Finset.mem_filter.mp hg).1
    change g ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    exact hga.2.1
  have hGminusPlanar : ∀ g ∈ Gminus, ¬ planarType η₂ ℓ X Y g := by
    intro g hg
    have hga := (hGAmem g).mp (Finset.mem_filter.mp hg).1
    change g ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    exact hga.2.2
  have hminusBound := aux1222_general_motion_bound_reversing η₁ η₂ ε C hη₁ hη₂
    hrel hη₂lt hε hC4 hCε hdual X Y m ℓ hm hXm hYm hℓ
    Gminus hGminusRev hGminusBucket hGminusLine hGminusPlanar
  let Q : Motion 3 := aux1222_orientationFlip
  let YQ : Finset (E 3) := Y.image Q
  have hYQcard : YQ.card = Y.card := Finset.card_image_of_injective _ Q.injective
  have hYmQ : (YQ.card : ℝ) ≤ m := by rw [hYQcard]; exact hYm
  let post : Motion 3 → Motion 3 := fun g => g.trans Q
  have hpostinj : Function.Injective post := by
    intro g g' h
    apply AffineIsometryEquiv.ext
    intro x
    apply Q.injective
    have hx := congrArg (fun u : Motion 3 => u x) h
    simpa [post] using hx
  let GplusQ : Finset (Motion 3) := Gplus.image post
  have hGplusQcard : GplusQ.card = Gplus.card := by
    dsimp [GplusQ]
    rw [Finset.card_image_of_injective _ hpostinj]
  have hGplusQRev : ∀ g ∈ GplusQ, reverseMotion g := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    have hdet := (Finset.mem_filter.mp hg₀).2
    exact aux1222_reverseMotion_trans_orientationFlip g₀ hdet
  have hcountPost (g : Motion 3) :
      matchCount X (Y.image Q) (g.trans Q) = matchCount X Y g := by
    change (matchPoints X (Y.image Q) (g.trans Q)).card = (matchPoints X Y g).card
    rw [aux1222_matchPoints_trans_image]
  have hGplusQBucket : ∀ g ∈ GplusQ, g ∈ motionBucket X (Y.image Q) ℓ := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    have hga := (hGAmem g₀).mp (Finset.mem_filter.mp hg₀).1
    change g₀ ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    change ℓ ≤ (matchCount X (Y.image Q) (g₀.trans Q) : ℝ) ∧
      (matchCount X (Y.image Q) (g₀.trans Q) : ℝ) < 2 * ℓ
    rw [hcountPost]
    exact hga.1
  have hGplusQLine : ∀ g ∈ GplusQ, nonLineType η₁ ℓ X (Y.image Q) g := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    have hga := (hGAmem g₀).mp (Finset.mem_filter.mp hg₀).1
    change g₀ ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    intro l
    change ((pointsOn (matchPoints X (Y.image Q) (g₀.trans Q)) l).card : ℝ) < η₁ * ℓ
    rw [aux1222_matchPoints_trans_image]
    exact hga.2.1 l
  have hGplusQPlanar : ∀ g ∈ GplusQ, ¬ planarType η₂ ℓ X (Y.image Q) g := by
    intro g hg hplanar
    rcases Finset.mem_image.mp hg with ⟨g₀, hg₀, rfl⟩
    have hga := (hGAmem g₀).mp (Finset.mem_filter.mp hg₀).1
    change g₀ ∈ motionBucket X Y ℓ ∧ _ ∧ _ at hga
    apply hga.2.2
    rcases hplanar with ⟨P, hP⟩
    refine ⟨P, ?_⟩
    rw [aux1222_matchPoints_trans_image X Y g₀ Q] at hP
    exact hP
  have hplusBound := aux1222_general_motion_bound_reversing η₁ η₂ ε C hη₁ hη₂
    hrel hη₂lt hε hC4 hCε hdual X (Y.image Q) m ℓ hm hXm hYmQ hℓ
    GplusQ hGplusQRev hGplusQBucket hGplusQLine hGplusQPlanar
  have hplusBound' : (Gplus.card : ℝ) ≤
      (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by
    rw [← hGplusQcard]
    exact hplusBound
  have hcover : GA ⊆ Gminus ∪ Gplus := by
    intro g hg
    rcases aux1222_motion_det_eq_one_or_neg_one g with hdet | hdet
    · exact Finset.mem_union.mpr <| Or.inr <|
        Finset.mem_filter.mpr ⟨hg, hdet⟩
    · exact Finset.mem_union.mpr <| Or.inl <|
        Finset.mem_filter.mpr ⟨hg, by simpa [reverseMotion] using hdet⟩
  have hcardGA : GA.card ≤ Gminus.card + Gplus.card := by
    exact le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  have hcardGAR : (GA.card : ℝ) ≤ (Gminus.card : ℝ) + (Gplus.card : ℝ) := by
    exact_mod_cast hcardGA
  have hbound : (GA.card : ℝ) ≤ K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by
    calc
      (GA.card : ℝ) ≤ (Gminus.card : ℝ) + (Gplus.card : ℝ) := hcardGAR
      _ ≤ (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) +
          (100000 : ℝ) * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := add_le_add hminusBound hplusBound'
      _ = K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by dsimp [K]; ring
  refine ⟨hAfinite, ?_⟩
  have hcardn : A.ncard = GA.card := by
    rw [Set.ncard_eq_toFinset_card A hAfinite]
  rw [hcardn]
  exact hbound
noncomputable def aux1222_planeCoordinates (P : Plane 3) [Nonempty P.1] : E 2 ≃ᵃⁱ[ℝ] P.1 := by
  let p : P.1 := Classical.choice inferInstance
  have hdim : Module.finrank ℝ P.1.direction = 2 := P.2.2
  let B : OrthonormalBasis (Fin 2) ℝ P.1.direction :=
    (stdOrthonormalBasis ℝ P.1.direction).reindex (finCongr hdim)
  let L : E 2 ≃ₗᵢ[ℝ] P.1.direction := B.repr.symm
  refine AffineIsometryEquiv.mk' (fun z => (L z) +ᵥ p) L 0 ?_
  intro z
  simp [L, p]
noncomputable def aux1222_motionOnPlanes (P Q : Plane 3) [Nonempty P.1] [Nonempty Q.1]
    (g : Motion 3) (h : P.1.map g.toAffineIsometry.toAffineMap = Q.1) : Motion 2 :=
  (aux1222_planeCoordinates P).trans
    ((P.1.isometryEquivMap g.toAffineIsometry).trans
      ((AffineIsometryEquiv.ofEq (P.1.map g.toAffineIsometry.toAffineMap) Q.1 h).trans
        (aux1222_planeCoordinates Q).symm))
theorem aux1222_motionOnPlanes_apply (P Q : Plane 3) [Nonempty P.1] [Nonempty Q.1]
    (g : Motion 3) (h : P.1.map g.toAffineIsometry.toAffineMap = Q.1) (x : P.1) :
    ∃ y : Q.1, (y : E 3) = g x ∧
      (aux1222_motionOnPlanes P Q g h) ((aux1222_planeCoordinates P).symm x) =
        (aux1222_planeCoordinates Q).symm y := by
  have hx : (g x : E 3) ∈ P.1.map g.toAffineIsometry.toAffineMap :=
    ⟨x, x.property, rfl⟩
  have hy : (g x : E 3) ∈ Q.1 := by
    simpa [h] using hx
  let y : Q.1 := ⟨g x, hy⟩
  refine ⟨y, rfl, ?_⟩
  simp [aux1222_motionOnPlanes, y]
  apply Subtype.ext
  rfl
theorem aux1222_plane_nonempty (P : Plane 3) : Nonempty P.1 := by
  rcases P.2.1 with ⟨p, hp⟩
  exact ⟨⟨p, hp⟩⟩
private instance planeSubtypeNonempty (P : Plane 3) : Nonempty P.1 := aux1222_plane_nonempty P
noncomputable def aux1222_planeImage (P : Plane 3) (g : Motion 3) : Plane 3 := by
  letI : Nonempty P.1 := aux1222_plane_nonempty P
  let T := P.1.isometryEquivMap g.toAffineIsometry
  refine ⟨P.1.map g.toAffineIsometry.toAffineMap, ?_, ?_⟩
  · change (g.toAffineIsometry '' (P.1 : Set (E 3))).Nonempty
    exact P.2.1.image g.toAffineIsometry
  · have hdim := LinearEquiv.finrank_eq T.linear
    rw [← hdim]
    exact P.2.2
theorem aux1222_plane_contains_line (P : Plane 3) : ∃ l : Line 3, l.1 ≤ P.1 := by
  have hdim : 0 < Module.finrank ℝ P.1.direction := by rw [P.2.2]; norm_num
  obtain ⟨v, hv⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := P.1.direction)).mp hdim
  rcases P.2.1 with ⟨p, hp⟩
  let q : E 3 := (v : E 3) +ᵥ p
  have hq : q ∈ P.1 := by
    rw [AffineSubspace.vadd_mem_iff_mem_direction (v : E 3) hp]
    exact v.property
  have hpq : p ≠ q := by
    intro h
    have hv0 : (v : E 3) = 0 := by
      simpa [q] using (congrArg (fun x : E 3 => x -ᵥ p) h).symm
    exact hv (Subtype.ext hv0)
  let l : Line 3 := aux1222_lineFlatOfDistinct_effective p q hpq
  refine ⟨l, ?_⟩
  change line[ℝ, p, q] ≤ P.1
  apply affineSpan_le_of_subset_coe
  intro x hx
  have hx' : x = p ∨ x = q := by simpa using hx
  rcases hx' with rfl | rfl
  · exact hp
  · exact hq
theorem aux1222_richestLine_attained (X : Finset (E 3)) (P : Plane 3) :
    ∃ l : Line 3, l.1 ≤ P.1 ∧
      (pointsOn X l).card = richestLineOccupancy X P := by
  classical
  let T : Set ℕ := {n | ∃ l : Line 3, l.1 ≤ P.1 ∧ (pointsOn X l).card = n}
  have hTnonempty : T.Nonempty := by
    obtain ⟨l, hl⟩ := aux1222_plane_contains_line P
    exact ⟨(pointsOn X l).card, l, hl, rfl⟩
  have hTfinite : T.Finite := by
    apply (Set.finite_Iic (pointsOn X P).card).subset
    intro n hn
    rcases hn with ⟨l, hl, rfl⟩
    apply Finset.card_le_card
    intro x hx
    simp only [pointsOn, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hl hx.2⟩
  have hs : sSup T ∈ T := hTnonempty.csSup_mem hTfinite
  rcases hs with ⟨l, hl, hcard⟩
  refine ⟨l, hl, ?_⟩
  simpa [richestLineOccupancy, T] using hcard
noncomputable def aux1222_planeReducedPoints (X : Finset (E 3)) (P : Plane 3)
    (l : Line 3) : Finset (E 3) :=
  (pointsOn X P).filter (fun x => x ∉ (l.1 : Set (E 3)))
theorem aux1222_planeReducedPoints_card (X : Finset (E 3)) (P : Plane 3)
    (l : Line 3) (hl : l.1 ≤ P.1)
    (hmax : (pointsOn X l).card = richestLineOccupancy X P) :
    (aux1222_planeReducedPoints X P l).card = effectiveSize X P := by
  classical
  have hlinefilter : (pointsOn X P).filter (fun x => x ∈ (l.1 : Set (E 3))) =
      pointsOn X l := by
    ext x
    simp only [pointsOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxX, hxP⟩, hxl⟩
      exact ⟨hxX, hxl⟩
    · intro hx
      exact ⟨⟨hx.1, hl hx.2⟩, hx.2⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := pointsOn X P) (fun x => x ∈ (l.1 : Set (E 3)))
  have hpartition' : (pointsOn X l).card + (aux1222_planeReducedPoints X P l).card =
      (pointsOn X P).card := by
    rw [← hlinefilter]
    simpa [aux1222_planeReducedPoints] using hpartition
  simp only [effectiveSize]
  rw [← hmax]
  omega
noncomputable def aux1222_planeReducedCoordinates (X : Finset (E 3)) (P : Plane 3)
    (l : Line 3) [Nonempty P.1] : Finset (E 2) :=
  (aux1222_planeReducedPoints X P l).attach.image fun x =>
    (aux1222_planeCoordinates P).symm
      ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
theorem aux1222_planeReducedCoordinates_card (X : Finset (E 3)) (P : Plane 3)
    (l : Line 3) [Nonempty P.1] :
    (aux1222_planeReducedCoordinates X P l).card = (aux1222_planeReducedPoints X P l).card := by
  classical
  let f : {x // x ∈ aux1222_planeReducedPoints X P l} → E 2 := fun x =>
    (aux1222_planeCoordinates P).symm
      ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
  have hf : Function.Injective f := by
    intro a b hab
    let pa : P.1 :=
      ⟨a.1, (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2⟩
    let pb : P.1 :=
      ⟨b.1, (Finset.mem_filter.mp (Finset.mem_filter.mp b.2).1).2⟩
    have hab' : (aux1222_planeCoordinates P).symm pa = (aux1222_planeCoordinates P).symm pb := by
      simpa [f, pa, pb] using hab
    have hp : pa = pb := (aux1222_planeCoordinates P).symm.injective hab'
    have hx : (a.1 : E 3) = b.1 := by
      have h := congrArg (fun x : P.1 => (x : E 3)) hp
      simpa [pa, pb] using h
    exact Subtype.ext hx
  change ((aux1222_planeReducedPoints X P l).attach.image f).card = _
  rw [Finset.card_image_of_injective _ hf]
  simp
noncomputable def aux1222_richestLineOf (X : Finset (E 3)) (P : Plane 3) : Line 3 :=
  Classical.choose (aux1222_richestLine_attained X P)
theorem aux1222_richestLineOf_spec (X : Finset (E 3)) (P : Plane 3) :
    (aux1222_richestLineOf X P).1 ≤ P.1 ∧
      (pointsOn X (aux1222_richestLineOf X P)).card = richestLineOccupancy X P :=
  Classical.choose_spec (aux1222_richestLine_attained X P)
theorem aux1222_planeReducedCoordinates_effective_card (X : Finset (E 3)) (P : Plane 3) :
    (aux1222_planeReducedCoordinates X P (aux1222_richestLineOf X P)).card = effectiveSize X P := by
  rw [aux1222_planeReducedCoordinates_card]
  exact aux1222_planeReducedPoints_card X P (aux1222_richestLineOf X P)
    (aux1222_richestLineOf_spec X P).1 (aux1222_richestLineOf_spec X P).2
theorem aux1222_planeReduced_mem_plane (X : Finset (E 3)) (P : Plane 3) (l : Line 3)
    {x : E 3} (hx : x ∈ aux1222_planeReducedPoints X P l) : x ∈ P.1 := by
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
theorem aux1222_planeReduced_matchCount (X Y : Finset (E 3)) (P Q : Plane 3)
    [Nonempty P.1] [Nonempty Q.1] (l l' : Line 3)
    (g : Motion 3) (h : P.1.map g.toAffineIsometry.toAffineMap = Q.1) :
    matchCount (aux1222_planeReducedCoordinates X P l) (aux1222_planeReducedCoordinates Y Q l')
      (aux1222_motionOnPlanes P Q g h) =
      ((aux1222_planeReducedPoints X P l).filter
        (fun x => g x ∈ aux1222_planeReducedPoints Y Q l')).card := by
  classical
  let A := (aux1222_planeReducedPoints X P l).filter
    (fun x => g x ∈ aux1222_planeReducedPoints Y Q l')
  let U := aux1222_planeReducedCoordinates X P l
  let V := aux1222_planeReducedCoordinates Y Q l'
  let f := aux1222_motionOnPlanes P Q g h
  let B := matchPoints U V f
  have hcard : A.card = B.card := by
    refine Finset.card_bij (s := A) (t := B)
      (fun x hx => (aux1222_planeCoordinates P).symm
        ⟨x, aux1222_planeReduced_mem_plane X P l (Finset.mem_filter.mp hx).1⟩)
      ?_ ?_ ?_
    · intro x hx
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, Finset.mem_attach _ _, ?_⟩
        rfl
      · obtain ⟨y, hyval, hycoord⟩ := aux1222_motionOnPlanes_apply P Q g h
          ⟨x, aux1222_planeReduced_mem_plane X P l (Finset.mem_filter.mp hx).1⟩
        rw [hycoord]
        apply Finset.mem_image.mpr
        let b : {z // z ∈ aux1222_planeReducedPoints Y Q l'} :=
          ⟨g x, (Finset.mem_filter.mp hx).2⟩
        refine ⟨b, Finset.mem_attach _ _, ?_⟩
        apply congrArg (fun z : Q.1 => (aux1222_planeCoordinates Q).symm z)
        exact Subtype.ext hyval.symm
    · intro x hx x' hx' heq
      have hplane :
          (⟨x, aux1222_planeReduced_mem_plane X P l (Finset.mem_filter.mp hx).1⟩ : P.1) =
          ⟨x', aux1222_planeReduced_mem_plane X P l (Finset.mem_filter.mp hx').1⟩ :=
        (aux1222_planeCoordinates P).symm.injective heq
      have hval := congrArg (fun z : P.1 => (z : E 3)) hplane
      exact hval
    · intro z hz
      have hz' : z ∈ U ∧ f z ∈ V := by
        exact (Finset.mem_filter.mp hz)
      rcases Finset.mem_image.mp hz'.1 with ⟨a, ha, haz⟩
      have haRed : a.1 ∈ aux1222_planeReducedPoints X P l := a.2
      let xP : P.1 := ⟨a.1, aux1222_planeReduced_mem_plane X P l haRed⟩
      obtain ⟨yQ, hyval, hycoord⟩ := aux1222_motionOnPlanes_apply P Q g h xP
      have hyV : (aux1222_planeCoordinates Q).symm yQ ∈ V := by
        rw [← hycoord, haz]
        exact hz'.2
      rcases Finset.mem_image.mp hyV with ⟨b, hb, hbcoord⟩
      have hbRed : b.1 ∈ aux1222_planeReducedPoints Y Q l' := b.2
      let bQ : Q.1 := ⟨b.1, aux1222_planeReduced_mem_plane Y Q l' hbRed⟩
      have hbEq : bQ = yQ :=
        (aux1222_planeCoordinates Q).symm.injective (by simpa [bQ] using hbcoord)
      have hgRed : g a.1 ∈ aux1222_planeReducedPoints Y Q l' := by
        have hval := congrArg (fun z : Q.1 => (z : E 3)) hbEq
        rw [hyval] at hval
        simpa [bQ] using hval.symm ▸ hbRed
      have hA : a.1 ∈ A := Finset.mem_filter.mpr ⟨haRed, hgRed⟩
      refine ⟨a.1, hA, ?_⟩
      simpa [U, f, haz, xP] using rfl
  change B.card = A.card
  rw [hcard]
theorem aux1222_flat_nonempty {d k : ℕ} (H : Flat d k) : Nonempty H.1 := by
  rcases H.2.1 with ⟨x, hx⟩
  exact ⟨⟨x, hx⟩⟩
noncomputable def aux1222_flatImage {d k : ℕ} (H : Flat d k) (g : Motion d) : Flat d k := by
  letI : Nonempty H.1 := aux1222_flat_nonempty H
  let T := H.1.isometryEquivMap g.toAffineIsometry
  refine ⟨H.1.map g.toAffineIsometry.toAffineMap, ?_, ?_⟩
  · change (g.toAffineIsometry '' (H.1 : Set (E d))).Nonempty
    exact H.2.1.image g.toAffineIsometry
  · have hdim := LinearEquiv.finrank_eq T.linear
    rw [← hdim]
    exact H.2.2
theorem aux1222_flatImage_mem {d k : ℕ} (H : Flat d k) (g : Motion d) (x : E d) :
    x ∈ (aux1222_flatImage H g).1 ↔ g.symm x ∈ H.1 := by
  change x ∈ (g.toAffineIsometry '' (H.1 : Set (E d))) ↔ g.symm x ∈ H.1
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g.symm x, hx, by simp⟩
theorem aux1222_flatImage_symm_mem {d k : ℕ} (H : Flat d k) (g : Motion d) (x : E d) :
    x ∈ (aux1222_flatImage H g.symm).1 ↔ g x ∈ H.1 := by
  simpa using aux1222_flatImage_mem H g.symm x
theorem aux1222_plane_matches_not_collinear (X Y : Finset (E 3)) (P : Plane 3)
    (η₁ η₂ ℓ : ℝ) (g : Motion 3) (hη₁ : 0 < η₁) (hη : η₁ < η₂)
    (hℓ : 0 < ℓ) (h2 : 2 ≤ η₂ * ℓ)
    (hOcc : η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card)
    (hnonline : nonLineType η₁ ℓ X Y g) :
    ¬ Collinear ℝ (pointsOn (matchPoints X Y g) P : Set (E 3)) := by
  classical
  let S := pointsOn (matchPoints X Y g) P
  intro hcol
  have hcard2 : 2 ≤ S.card := by
    dsimp [S]
    have hreal : (2 : ℝ) ≤ (pointsOn (matchPoints X Y g) P).card := by
      exact le_trans h2 hOcc
    exact_mod_cast hreal
  obtain ⟨L, hL⟩ := aux1222_exists_line_containing_of_collinear_effective hcard2 hcol
  have hsub : S ⊆ pointsOn (matchPoints X Y g) L := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hL x hx⟩
  have hcard : S.card ≤ (pointsOn (matchPoints X Y g) L).card := Finset.card_le_card hsub
  have hcardR : (S.card : ℝ) ≤ (pointsOn (matchPoints X Y g) L).card := Nat.cast_le.mpr hcard
  have hline := hnonline L
  change ((pointsOn (matchPoints X Y g) L).card : ℝ) < η₁ * ℓ at hline
  change η₂ * ℓ ≤ (S.card : ℝ) at hOcc
  have hηprod : η₁ * ℓ < η₂ * ℓ := mul_lt_mul_of_pos_right hη hℓ
  linarith
theorem aux1222_reduced_plane_matches_lower (η₁ η₂ ℓ : ℝ) (X Y : Finset (E 3))
    (P Q : Plane 3) (g : Motion 3) (hη : η₁ < η₂) (hℓ : 0 < ℓ)
    (hmap : P.1.map g.toAffineIsometry.toAffineMap = Q.1)
    (hOcc : η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card)
    (hnonline : nonLineType η₁ ℓ X Y g) (l l' : Line 3)
    (hl : l.1 ≤ P.1) (hl' : l'.1 ≤ Q.1) :
    Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤
      matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g := by
  classical
  let M := matchPoints X Y g
  let S := pointsOn M P
  let Lpre : Line 3 := aux1222_flatImage l' g.symm
  let Drop1 := S.filter (fun x => x ∈ (l.1 : Set (E 3)))
  let S0 := S.filter (fun x => x ∉ (l.1 : Set (E 3)))
  let Drop2 := S0.filter (fun x => x ∈ (Lpre.1 : Set (E 3)))
  let Keep := S0.filter (fun x => x ∉ (Lpre.1 : Set (E 3)))
  have hDrop1 : Drop1 ⊆ pointsOn M l := by
    intro x hx
    simp only [Drop1, S, pointsOn, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨hxM, hxP⟩, hxl⟩
    exact ⟨hxM, hxl⟩
  have hDrop2 : Drop2 ⊆ pointsOn M Lpre := by
    intro x hx
    simp only [Drop2, S0, S, pointsOn, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨⟨hxM, hxP⟩, hxnotl⟩, hxpre⟩
    exact ⟨hxM, hxpre⟩
  have hDrop1R : (Drop1.card : ℝ) < η₁ * ℓ :=
    (Nat.cast_le.mpr (Finset.card_le_card hDrop1)).trans_lt (hnonline l)
  have hDrop2R : (Drop2.card : ℝ) < η₁ * ℓ :=
    (Nat.cast_le.mpr (Finset.card_le_card hDrop2)).trans_lt (hnonline Lpre)
  have hpart1 := Finset.card_filter_add_card_filter_not
    (s := S) (fun x => x ∈ (l.1 : Set (E 3)))
  have hpart1' : Drop1.card + S0.card = S.card := by
    simpa [Drop1, S0] using hpart1
  have hpart2 := Finset.card_filter_add_card_filter_not
    (s := S0) (fun x => x ∈ (Lpre.1 : Set (E 3)))
  have hpart2' : Drop2.card + Keep.card = S0.card := by
    simpa [Drop2, Keep] using hpart2
  have hKeepR : (η₂ - 2 * η₁) * ℓ < (Keep.card : ℝ) := by
    have hSreal : η₂ * ℓ ≤ (S.card : ℝ) := by simpa [S] using hOcc
    have hpart1R : (Drop1.card : ℝ) + S0.card = S.card := by exact_mod_cast hpart1'
    have hpart2R : (Drop2.card : ℝ) + Keep.card = S0.card := by exact_mod_cast hpart2'
    have hηprod : η₁ * ℓ < η₂ * ℓ := mul_lt_mul_of_pos_right hη hℓ
    linarith
  have hKeepSub : Keep ⊆
      matchPoints (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g := by
    intro x hx
    simp only [Keep, S0, S, M, Finset.mem_filter, pointsOn, matchPoints] at hx
    rcases hx with ⟨⟨⟨hmatch, hxP⟩, hxnotl⟩, hxnotpre⟩
    rcases hmatch with ⟨hxX, hgxY⟩
    have hgxQ : g x ∈ Q.1 := by
      have hxmap : g x ∈ P.1.map g.toAffineIsometry.toAffineMap := ⟨x, hxP, rfl⟩
      simpa [hmap] using hxmap
    have hgxnotl : g x ∉ (l'.1 : Set (E 3)) := by
      intro hgxl
      have hxpre : x ∈ (Lpre.1 : Set (E 3)) :=
        (aux1222_flatImage_symm_mem l' g x).2 hgxl
      exact hxnotpre hxpre
    have hxbase : x ∈ pointsOn X P := by simp [pointsOn, hxX, hxP]
    have hxred : x ∈ aux1222_planeReducedPoints X P l := by
      change x ∈ (pointsOn X P).filter (fun y => y ∉ (l.1 : Set (E 3)))
      exact Finset.mem_filter.mpr ⟨hxbase, hxnotl⟩
    have hgxbase : g x ∈ pointsOn Y Q := by simp [pointsOn, hgxY, hgxQ]
    have hgxred : g x ∈ aux1222_planeReducedPoints Y Q l' := by
      change g x ∈ (pointsOn Y Q).filter (fun y => y ∉ (l'.1 : Set (E 3)))
      exact Finset.mem_filter.mpr ⟨hgxbase, hgxnotl⟩
    change x ∈ (aux1222_planeReducedPoints X P l).filter
      (fun y => g y ∈ aux1222_planeReducedPoints Y Q l')
    exact Finset.mem_filter.mpr ⟨hxred, hgxred⟩
  have hKeepCard : Keep.card ≤
      matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g := by
    change Keep.card ≤
      (matchPoints (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g).card
    exact Finset.card_le_card hKeepSub
  have hceil : Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤ Keep.card := by
    exact Nat.ceil_le.mpr (le_of_lt hKeepR)
  exact hceil.trans hKeepCard
theorem aux1222_reduced_matchCount_le_source (X Y : Finset (E 3)) (g : Motion 3) :
    matchCount X Y g ≤ X.card := by
  change (matchPoints X Y g).card ≤ X.card
  simp only [matchPoints]
  exact Finset.card_filter_le _ _
theorem aux1222_reduced_matchCount_le_target (X Y : Finset (E 3)) (g : Motion 3) :
    matchCount X Y g ≤ Y.card := by
  classical
  let M := matchPoints X Y g
  have himage : (M.image g).card = M.card := Finset.card_image_of_injective _ g.injective
  have hsub : M.image g ⊆ Y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  change M.card ≤ Y.card
  calc
    M.card = (M.image g).card := himage.symm
    _ ≤ Y.card := Finset.card_le_card hsub
theorem aux1222_planar_witness_effective_sizes (η₁ η₂ ℓ : ℝ)
    (hη : η₁ < η₂) (hℓ : 0 < ℓ) (X Y : Finset (E 3)) (g : Motion 3)
    (P : Plane 3) (hOcc : η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card)
    (hnonline : nonLineType η₁ ℓ X Y g) :
    Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤ effectiveSize X P ∧
      Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤ effectiveSize Y (aux1222_planeImage P g) := by
  let Q := aux1222_planeImage P g
  let l := aux1222_richestLineOf X P
  let l' := aux1222_richestLineOf Y Q
  have hred := aux1222_reduced_plane_matches_lower η₁ η₂ ℓ X Y P Q g hη hℓ
    (show P.1.map g.toAffineIsometry.toAffineMap = Q.1 from rfl)
    hOcc hnonline l l' (aux1222_richestLineOf_spec X P).1 (aux1222_richestLineOf_spec Y Q).1
  have hcountX := aux1222_reduced_matchCount_le_source
    (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g
  have hcountY := aux1222_reduced_matchCount_le_target
    (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g
  refine ⟨?_, ?_⟩
  · calc
      Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤
          matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g := hred
      _ ≤ (aux1222_planeReducedPoints X P l).card := hcountX
      _ = effectiveSize X P :=
        aux1222_planeReducedPoints_card X P l (aux1222_richestLineOf_spec X P).1 (aux1222_richestLineOf_spec X P).2
  · calc
      Nat.ceil ((η₂ - 2 * η₁) * ℓ) ≤
          matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g := hred
      _ ≤ (aux1222_planeReducedPoints Y Q l').card := hcountY
      _ = effectiveSize Y Q :=
        aux1222_planeReducedPoints_card Y Q l' (aux1222_richestLineOf_spec Y Q).1 (aux1222_richestLineOf_spec Y Q).2
theorem aux1222_nat_dyadic_level_spec (e k n : ℕ) (hk : 0 < k) (hke : k ≤ e)
    (hen : e ≤ n) :
    ∃ j : ℕ, j ≤ Nat.log 4 n ∧ k * 4 ^ j ≤ e ∧ e < k * 4 ^ (j + 1) := by
  let j : ℕ := Nat.log 4 (e / k)
  have hqpos : 0 < e / k := Nat.div_pos hke hk
  have hqne : e / k ≠ 0 := Nat.ne_of_gt hqpos
  have hpowlo : 4 ^ j ≤ e / k := by
    exact Nat.pow_log_le_self 4 hqne
  have hlo : k * 4 ^ j ≤ e := by
    calc
      k * 4 ^ j ≤ k * (e / k) := Nat.mul_le_mul_left k hpowlo
      _ = (e / k) * k := by ring
      _ ≤ e := Nat.div_mul_le_self e k
  have hqhi : e / k < 4 ^ (j + 1) := by
    simpa [j, Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (e / k))
  have hhi' : e < 4 ^ (j + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp hqhi
  have hhi : e < k * 4 ^ (j + 1) := by simpa [Nat.mul_comm] using hhi'
  have hquot : e / k ≤ n := (Nat.div_le_self e k).trans hen
  refine ⟨j, ?_, hlo, hhi⟩
  dsimp [j]
  exact Nat.log_mono_right hquot
theorem aux1222_sum_half_powers_eq (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
theorem aux1222_sum_half_powers_le_two (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  rw [aux1222_sum_half_powers_eq]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ N := pow_nonneg (by norm_num) _
  linarith
theorem aux1222_nat_dyadic_inv_sqrt (k j : ℕ) (hk : 0 < k) :
    ((k * 4 ^ j : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) =
      (k : ℝ) ^ ((-1 : ℝ) / 2) * (1 / 2 : ℝ) ^ j := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hpow0 : 0 ≤ (4 : ℝ) ^ j := by positivity
  have h4 : (4 : ℝ) ^ ((-1 : ℝ) / 2) = (1 / 2 : ℝ) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)) (1 / 2),
      ← Real.sqrt_eq_rpow (4 : ℝ)]
    norm_num
  have hpow : ((4 : ℝ) ^ j) ^ ((-1 : ℝ) / 2) = (1 / 2 : ℝ) ^ j := by
    rw [← Real.rpow_natCast (4 : ℝ) j]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ)) (j : ℝ) ((-1 : ℝ) / 2)]
    rw [show (j : ℝ) * ((-1 : ℝ) / 2) = ((-1 : ℝ) / 2) * j by ring]
    rw [Real.rpow_mul_natCast (by norm_num : 0 ≤ (4 : ℝ)) ((-1 : ℝ) / 2) j, h4]
  push_cast
  rw [Real.mul_rpow hk0 hpow0, hpow]
theorem aux1222_rpow_three_halves_ratio (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ ((3 : ℝ) / 2) / (x ^ 2 * y ^ 2) =
      x ^ ((-1 : ℝ) / 2) * y ^ ((-1 : ℝ) / 2) := by
  have hsubx : x ^ ((3 : ℝ) / 2) / x ^ 2 = x ^ ((-1 : ℝ) / 2) := by
    have hthree : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hx,
        Real.rpow_one, ← Real.sqrt_eq_rpow x]
    have hminus : x ^ ((-1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow x]
    rw [hthree, hminus]
    field_simp [ne_of_gt hx, ne_of_gt (Real.sqrt_pos.2 hx)]
    rw [Real.sq_sqrt hx.le]
  have hsuby : y ^ ((3 : ℝ) / 2) / y ^ 2 = y ^ ((-1 : ℝ) / 2) := by
    have hthree : y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hy,
        Real.rpow_one, ← Real.sqrt_eq_rpow y]
    have hminus : y ^ ((-1 : ℝ) / 2) = (Real.sqrt y)⁻¹ := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (le_of_lt hy), ← Real.sqrt_eq_rpow y]
    rw [hthree, hminus]
    field_simp [ne_of_gt hy, ne_of_gt (Real.sqrt_pos.2 hy)]
    rw [Real.sq_sqrt hy.le]
  rw [Real.mul_rpow hx.le hy.le]
  calc
    _ = (x ^ ((3 : ℝ) / 2) / x ^ 2) *
        (y ^ ((3 : ℝ) / 2) / y ^ 2) := by
          field_simp [ne_of_gt (pow_pos hx 2), ne_of_gt (pow_pos hy 2)] <;> ring
    _ = _ := by rw [hsubx, hsuby]
set_option maxHeartbeats 12000000 in
theorem aux1222_planar_pair_motion_bound (Cplan : ℝ)
    (hPlanar : ∀ (U V : Finset (E 2)) (k : ℕ), 3 ≤ k → k ≤ min U.card V.card →
      FiniteCardBound (richMotions U V k)
        (Cplan * ((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2))
    (η₁ η₂ ℓ : ℝ) (hη₁ : 0 < η₁)
    (hη : η₁ < η₂) (hℓ : 0 < ℓ) (h2 : 2 ≤ η₂ * ℓ)
    (k : ℕ) (hk : 3 ≤ k) (X Y : Finset (E 3)) (P Q : Plane 3)
    [Nonempty P.1] [Nonempty Q.1] (l l' : Line 3)
    (hU : k ≤ (aux1222_planeReducedCoordinates X P l).card)
    (hV : k ≤ (aux1222_planeReducedCoordinates Y Q l').card) :
    FiniteCardBound
        {g : Motion 3 | P.1.map g.toAffineIsometry.toAffineMap = Q.1 ∧
          η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card ∧
          nonLineType η₁ ℓ X Y g ∧
          k ≤ matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g}
        (2 * Cplan *
          (((aux1222_planeReducedCoordinates X P l).card : ℝ) *
            (aux1222_planeReducedCoordinates Y Q l').card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2) := by
  classical
  let U := aux1222_planeReducedCoordinates X P l
  let V := aux1222_planeReducedCoordinates Y Q l'
  let G : Set (Motion 3) := {g | P.1.map g.toAffineIsometry.toAffineMap = Q.1 ∧
    η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card ∧
    nonLineType η₁ ℓ X Y g ∧
    k ≤ matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g}
  have hGsubset : G ⊆
      {g : Motion 3 | ¬ Collinear ℝ (matchPoints X Y g : Set (E 3))} := by
    intro g hg hcol
    have hnot := aux1222_plane_matches_not_collinear X Y P η₁ η₂ ℓ g hη₁ hη hℓ h2
      hg.2.1 hg.2.2.1
    have hsub : (pointsOn (matchPoints X Y g) P : Set (E 3)) ⊆
        (matchPoints X Y g : Set (E 3)) := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    exact hnot (Collinear.subset hsub hcol)
  have hGfinite : G.Finite := (spatial_motions_finite X Y).subset hGsubset
  have hGcard : (G.ncard : ℝ) ≤ 2 * Cplan *
      (((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2) := by
    let Gfin := hGfinite.toFinset
    let G' := Gfin.attach
    let φ : {g // g ∈ Gfin} → Motion 2 := fun g =>
      aux1222_motionOnPlanes P Q g.1 ((hGfinite.mem_toFinset (a := g.1)).mp g.2 |>.1)
    let F : Finset (Motion 2) := G'.image φ
    let R : Set (Motion 2) := richMotions U V k
    have hR := hPlanar U V k hk (Nat.le_min.mpr ⟨hU, hV⟩)
    have hRfinite : R.Finite := by
      change (richMotions U V k).Finite
      exact hR.1
    have hRbound : (R.ncard : ℝ) ≤ Cplan *
        (((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2) := by
      change ((richMotions U V k).ncard : ℝ) ≤ _
      calc
        _ ≤ Cplan * ((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 := hR.2
        _ = Cplan * (((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2) := by ring
    have hFsubset : (F : Set (Motion 2)) ⊆ R := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
      have hgG : g.1 ∈ G := (hGfinite.mem_toFinset (a := g.1)).mp g.2
      rcases hgG with ⟨hmap, hocc, hline, hcnt⟩
      let hmap' := (hGfinite.mem_toFinset (a := g.1)).mp g.2 |>.1
      have hmem : φ g ∈ richMotions U V k := by
        simp only [richMotions, Set.mem_setOf_eq]
        rw [show φ g = aux1222_motionOnPlanes P Q g.1 hmap' from rfl]
        rw [aux1222_planeReduced_matchCount X Y P Q l l' g.1 hmap']
        exact_mod_cast hcnt
      exact hmem
    have hFcard : (F.card : ℝ) ≤ (R.ncard : ℝ) := by
      have hsub : F ⊆ hRfinite.toFinset := by
        intro f hf
        exact (hRfinite.mem_toFinset (a := f)).2 (hFsubset (Finset.mem_coe.mpr hf))
      rw [Set.ncard_eq_toFinset_card R hRfinite]
      exact_mod_cast Finset.card_le_card hsub
    have hmap : ∀ g ∈ G', φ g ∈ F := fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩
    have hsumNat := Finset.card_eq_sum_card_fiberwise hmap
    have hsum : (G'.card : ℝ) =
        ∑ f ∈ F, ((G'.filter (fun g => φ g = f)).card : ℝ) := by
      exact_mod_cast hsumNat
    have hfiber (f : Motion 2) (hf : f ∈ F) :
        ((G'.filter (fun g => φ g = f)).card : ℝ) ≤ 2 := by
      let T := G'.filter (fun g => φ g = f)
      by_cases hT : T.Nonempty
      · obtain ⟨g₀, hg₀⟩ := hT
        have hg₀G : g₀.1 ∈ G := (hGfinite.mem_toFinset (a := g₀.1)).mp g₀.2
        have hnoncol := aux1222_plane_matches_not_collinear X Y P η₁ η₂ ℓ g₀.1 hη₁ hη hℓ h2
          hg₀G.2.1 hg₀G.2.2.1
        obtain ⟨a, ha, b, hb, c, hc, habc⟩ :=
          aux1222_exists_noncollinear_triple_of_not_collinear
            (pointsOn (matchPoints X Y g₀.1) P)
            hnoncol
        have haM : a ∈ matchPoints X Y g₀.1 := (Finset.mem_filter.mp ha).1
        have hbM : b ∈ matchPoints X Y g₀.1 := (Finset.mem_filter.mp hb).1
        have hcM : c ∈ matchPoints X Y g₀.1 := (Finset.mem_filter.mp hc).1
        let aP : P.1 := ⟨a, (Finset.mem_filter.mp ha).2⟩
        let bP : P.1 := ⟨b, (Finset.mem_filter.mp hb).2⟩
        let cP : P.1 := ⟨c, (Finset.mem_filter.mp hc).2⟩
        let u := g₀.1 a
        let v := g₀.1 b
        let w := g₀.1 c
        let Tri : Set (Motion 3) := {g | g a = u ∧ g b = v ∧ g c = w}
        have hTri := aux1222_finite_motions_with_triangle_images a b c u v w habc
        have hmapTri : (T : Set {g // g ∈ Gfin}).MapsTo (fun g => g.1) hTri.1.toFinset := by
          intro g hg
          have hgG : g.1 ∈ G := (hGfinite.mem_toFinset (a := g.1)).mp g.2
          have hφ : φ g = φ g₀ := by
            exact (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hg₀).2.symm
          have hEqAt (x : E 3) (hx : x ∈ P.1) : g.1 x = g₀.1 x := by
            let xP : P.1 := ⟨x, hx⟩
            obtain ⟨y, hy, hycoord⟩ := aux1222_motionOnPlanes_apply P Q g.1 hgG.1 xP
            obtain ⟨y₀, hy₀, hycoord₀⟩ := aux1222_motionOnPlanes_apply P Q g₀.1 hg₀G.1 xP
            have hcoords : (aux1222_planeCoordinates Q).symm y = (aux1222_planeCoordinates Q).symm y₀ := by
              calc
                (aux1222_planeCoordinates Q).symm y = (φ g) ((aux1222_planeCoordinates P).symm xP) := hycoord.symm
                _ = (φ g₀) ((aux1222_planeCoordinates P).symm xP) := by
                  exact congrArg (fun m : Motion 2 => m ((aux1222_planeCoordinates P).symm xP)) hφ
                _ = (aux1222_planeCoordinates Q).symm y₀ := hycoord₀
            have hyy : y = y₀ := (aux1222_planeCoordinates Q).symm.injective hcoords
            have hval := congrArg (fun z : Q.1 => (z : E 3)) hyy
            rw [hy, hy₀] at hval
            exact hval
          have hta : g.1 a = u := by simpa [u] using hEqAt a aP.property
          have htb : g.1 b = v := by simpa [v] using hEqAt b bP.property
          have htc : g.1 c = w := by simpa [w] using hEqAt c cP.property
          exact (hTri.1.mem_toFinset (a := g.1)).2 ⟨hta, htb, htc⟩
        have hinj : ((G'.filter (fun g => φ g = f)) : Set {g // g ∈ Gfin}).InjOn
            (fun g => g.1) := by
          intro g hg g' hg' heq
          exact Subtype.ext heq
        have hcardNat : (G'.filter (fun g => φ g = f)).card ≤ hTri.1.toFinset.card :=
          Finset.card_le_card_of_injOn (fun g : {g // g ∈ Gfin} => g.1) hmapTri hinj
        have hcardR : (T.card : ℝ) ≤ (Tri.ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card Tri hTri.1]
          exact_mod_cast hcardNat
        exact hcardR.trans hTri.2
      · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        have hTempty' : G'.filter (fun g => φ g = f) = ∅ := by
          simpa [T] using hTempty
        simp [hTempty']
    have hsumle :
        (∑ f ∈ F, ((G'.filter (fun g => φ g = f)).card : ℝ)) ≤
          ∑ f ∈ F, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      exact hfiber f hf
    have hGcardR : (G.ncard : ℝ) = (G'.card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card G hGfinite]
      change (Gfin.card : ℝ) = (Gfin.attach.card : ℝ)
      simp
    calc
      (G.ncard : ℝ) = (G'.card : ℝ) := hGcardR
      _ = ∑ f ∈ F, ((G'.filter (fun g => φ g = f)).card : ℝ) := hsum
      _ ≤ ∑ f ∈ F, (2 : ℝ) := hsumle
      _ = 2 * F.card := by simp [mul_comm]
      _ ≤ 2 * (R.ncard : ℝ) := mul_le_mul_of_nonneg_left hFcard (by norm_num)
      _ ≤ 2 * (Cplan * (((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hRbound (by norm_num)
      _ = 2 * Cplan * (((U.card : ℝ) * V.card) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2) := by ring
  change FiniteCardBound G _
  constructor
  · exact hGfinite
  · calc
      (G.ncard : ℝ) ≤ 2 * Cplan *
          ((((aux1222_planeReducedCoordinates X P l).card : ℝ) *
            (aux1222_planeReducedCoordinates Y Q l').card) ^ ((3 : ℝ) / 2) /
              (k : ℝ) ^ 2) := by
            simpa [U, V] using hGcard
      _ = 2 * Cplan *
          (((aux1222_planeReducedCoordinates X P l).card : ℝ) *
            (aux1222_planeReducedCoordinates Y Q l').card) ^ ((3 : ℝ) / 2) /
              (k : ℝ) ^ 2 := by ring
theorem aux1222_effective_plane_power_sum_bound (Ceff Keff : ℝ) (hKeff : 0 < Keff)
    (hEff : ∀ (X : Finset (E 3)) (m H : ℝ), 1 ≤ m →
      (X.card : ℝ) ≤ m → Ceff * m ^ ((2 : ℝ) / 3) ≤ H →
      FiniteCardBound {P : Plane 3 | H ≤ (effectiveSize X P : ℝ)}
        (Keff * m ^ 2 / H ^ 2))
    (X : Finset (E 3)) (m H : ℝ) (hm : 1 ≤ m) (hXm : (X.card : ℝ) ≤ m)
    (hthreshold : Ceff * m ^ ((2 : ℝ) / 3) ≤ H)
    (S : Finset (Plane 3)) (hS : ∀ P ∈ S, H ≤ (effectiveSize X P : ℝ))
    (k : ℕ) (hkEq : k = Nat.ceil H) (hk : 0 < k) :
    (∑ P ∈ S, (effectiveSize X P : ℝ) ^ ((3 : ℝ) / 2)) ≤
      16 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let N : ℕ := Nat.log 4 (X.card + 1) + 1
  let J : Finset ℕ := Finset.range N
  let e (P : Plane 3) : ℕ := effectiveSize X P
  let term (P : Plane 3) (j : ℕ) : ℝ :=
    if k * 4 ^ j ≤ e P then
      ((4 * (k * 4 ^ j) : ℕ) : ℝ) ^ ((3 : ℝ) / 2)
    else 0
  have hkH : H ≤ (k : ℝ) := by
    rw [hkEq]
    exact Nat.le_ceil H
  have hpointwise (P : Plane 3) (hP : P ∈ S) :
      (e P : ℝ) ^ ((3 : ℝ) / 2) ≤ ∑ j ∈ J, term P j := by
    have hke : k ≤ e P := by
      have hceil : Nat.ceil H ≤ e P := Nat.ceil_le.mpr (hS P hP)
      simpa [hkEq] using hceil
    have heX : e P ≤ X.card := by
      dsimp [e, effectiveSize]
      exact (Nat.sub_le _ _).trans (Finset.card_filter_le _ _)
    have hen : e P ≤ X.card + 1 := by omega
    obtain ⟨j, hjlog, hjlo, hjhi⟩ :=
      aux1222_nat_dyadic_level_spec (e P) k (X.card + 1) hk hke hen
    have hjmem : j ∈ J := by
      simp [J, N]
      exact hjlog
    have hjle : e P ≤ 4 * (k * 4 ^ j) := by
      have hmul : k * 4 ^ (j + 1) = 4 * (k * 4 ^ j) := by
        rw [pow_succ]
        ring
      rw [← hmul]
      exact Nat.le_of_lt hjhi
    have hpow : (e P : ℝ) ^ ((3 : ℝ) / 2) ≤
        ((4 * (k * 4 ^ j) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
      · exact_mod_cast hjle
      · norm_num
    have hterm : (e P : ℝ) ^ ((3 : ℝ) / 2) ≤ term P j := by
      simpa [term, hjlo, Nat.cast_mul, Nat.cast_pow] using hpow
    exact hterm.trans (Finset.single_le_sum (f := term P)
      (fun j' hj' => by positivity [term]) hjmem)
  have hsumPointwise :
      (∑ P ∈ S, (e P : ℝ) ^ ((3 : ℝ) / 2)) ≤
        ∑ P ∈ S, ∑ j ∈ J, term P j := by
    apply Finset.sum_le_sum
    intro P hP
    exact hpointwise P hP
  have hswap :
      (∑ P ∈ S, ∑ j ∈ J, term P j) =
        ∑ j ∈ J, ∑ P ∈ S, term P j := by rw [Finset.sum_comm]
  have htermBound (j : ℕ) (hj : j ∈ J) :
      (∑ P ∈ S, term P j) ≤
        8 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
    let t : ℕ := k * 4 ^ j
    let Tail : Set (Plane 3) := {P | (t : ℝ) ≤ (effectiveSize X P : ℝ)}
    have hpowNat : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    have hkTnat : k ≤ t := by
      dsimp [t]
      calc
        k = k * 1 := by simp
        _ ≤ k * 4 ^ j := Nat.mul_le_mul_left k hpowNat
    have htH : Ceff * m ^ ((2 : ℝ) / 3) ≤ (t : ℝ) := by
      calc
        Ceff * m ^ ((2 : ℝ) / 3) ≤ H := hthreshold
        _ ≤ (k : ℝ) := hkH
        _ ≤ (t : ℝ) := by exact_mod_cast hkTnat
    have hTail := hEff X m (t : ℝ) hm hXm htH
    have hTailSub : (S.filter (fun P => t ≤ e P) : Set (Plane 3)) ⊆ Tail := by
      intro P hP
      have hPe : t ≤ e P := (Finset.mem_filter.mp hP).2
      change (t : ℝ) ≤ (effectiveSize X P : ℝ)
      exact_mod_cast hPe
    have hFilterSub : S.filter (fun P => t ≤ e P) ⊆ hTail.1.toFinset := by
      intro P hP
      exact (hTail.1.mem_toFinset).2 (hTailSub (Finset.mem_coe.mpr hP))
    have hFilterCard :
        ((S.filter (fun P => t ≤ e P)).card : ℝ) ≤
          Keff * m ^ 2 / (t : ℝ) ^ 2 := by
      have hnat := Finset.card_le_card hFilterSub
      have hTailBound' := hTail.2
      rw [Set.ncard_eq_toFinset_card Tail hTail.1] at hTailBound'
      calc
        _ ≤ (hTail.1.toFinset.card : ℝ) := by exact_mod_cast hnat
        _ ≤ Keff * m ^ 2 / (t : ℝ) ^ 2 := hTailBound'
    let A : ℝ := ((4 * t : ℕ) : ℝ) ^ ((3 : ℝ) / 2)
    have hAover : A / (t : ℝ) ^ 2 = 8 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have htpos : 0 < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le hk hkTnat)
      have hratio := aux1222_rpow_three_halves_ratio 1 (t : ℝ) (by norm_num) htpos
      have hfour : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        norm_num
      have hmul :
          ((4 : ℝ) * (t : ℝ)) ^ ((3 : ℝ) / 2) =
            (4 : ℝ) ^ ((3 : ℝ) / 2) * (t : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) (le_of_lt htpos)
      dsimp [A]
      rw [Nat.cast_mul]
      norm_num
      rw [hmul, hfour]
      have hratio' : (t : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ 2 =
          (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
        norm_num at hratio
        simpa only [one_mul, one_pow, Real.one_rpow] using hratio
      calc
        8 * (t : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ 2 =
            8 * ((t : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ 2) := by ring
        _ = 8 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hratio']
    have hsumFilter :
        (∑ P ∈ S, term P j) =
          ((S.filter (fun P => t ≤ e P)).card : ℝ) * A := by
      rw [← Finset.sum_filter]
      simp [term, A, t, mul_comm]
    have hA_nonneg : 0 ≤ A := by positivity
    have hbound :
        ((S.filter (fun P => t ≤ e P)).card : ℝ) * A ≤
          8 * Keff * m ^ 2 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have htpos : 0 < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le hk hkTnat)
      calc
        _ ≤ (Keff * m ^ 2 / (t : ℝ) ^ 2) * A :=
          mul_le_mul_of_nonneg_right hFilterCard hA_nonneg
        _ = Keff * m ^ 2 * (A / (t : ℝ) ^ 2) := by
          field_simp [ne_of_gt htpos]
        _ = 8 * Keff * m ^ 2 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hAover]
          ring
    have hInv :
        (t : ℝ) ^ (-(1 / 2 : ℝ)) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
      have hInv0 := aux1222_nat_dyadic_inv_sqrt k j hk
      norm_num at hInv0
      simpa [t] using hInv0
    rw [hsumFilter]
    calc
      ((S.filter (fun P => t ≤ e P)).card : ℝ) * A ≤
          8 * Keff * m ^ 2 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := hbound
      _ = 8 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
        rw [hInv]
        ring
  have hsumLevels :
      (∑ j ∈ J, 8 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / 2 : ℝ) ^ j) ≤ 16 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    let A : ℝ := 8 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hgeo := aux1222_sum_half_powers_le_two N
    calc
      (∑ j ∈ J, A * (1 / 2 : ℝ) ^ j) = A * ∑ j ∈ J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
      _ ≤ A * 2 := mul_le_mul_of_nonneg_left (by simpa [J, N] using hgeo) hA
      _ = 16 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp [A]; ring
  calc
    _ ≤ ∑ P ∈ S, ∑ j ∈ J, term P j := hsumPointwise
    _ = ∑ j ∈ J, ∑ P ∈ S, term P j := hswap
    _ ≤ ∑ j ∈ J,
        8 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          exact htermBound j hj
    _ ≤ 16 * Keff * m ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := hsumLevels
theorem planar_type_motion_bound (η₁ η₂ : ℝ) (hη₁ : 0 < η₁) (hη₂ : η₂ < 1)
    (hsmall : 2 * η₁ < η₂) : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (X Y : Finset (E 3)) (m ℓ : ℝ), 1 ≤ m → (X.card : ℝ) ≤ m →
      (Y.card : ℝ) ≤ m → C * m ^ ((2 : ℝ) / 3) ≤ ℓ →
      FiniteCardBound {g : Motion 3 | g ∈ motionBucket X Y ℓ ∧
        nonLineType η₁ ℓ X Y g ∧ planarType η₂ ℓ X Y g}
        (K * m ^ 4 / ℓ ^ 3) := by
  classical
  obtain ⟨Ceff, Keff, hCeff, hKeff, hEff⟩ := mot_effective_planes
  obtain ⟨Cplan, hCplan, hPlanar⟩ := ci_planar_motions
  let τ : ℝ := η₂ - 2 * η₁
  have hτ : 0 < τ := by dsimp [τ]; linarith [hsmall]
  let C : ℝ := max (Ceff / τ) (max (8 / τ) (3 / τ)) + 1
  let K : ℝ := 512 * Cplan * Keff ^ 2 / τ ^ 3 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C, K, hC, hK, ?_⟩
  intro X Y m ℓ hm hXm hYm hℓ
  have hmpos : 0 < m := by linarith
  have hmPow : 1 ≤ m ^ ((2 : ℝ) / 3) := Real.one_le_rpow hm (by norm_num)
  have hpowpos : 0 < m ^ ((2 : ℝ) / 3) := by positivity
  have hℓpos : 0 < ℓ :=
    lt_of_lt_of_le (mul_pos hC hpowpos) hℓ
  let Hbase : ℝ := τ * ℓ
  have hC8 : 8 / τ ≤ C := by
    dsimp [C]
    calc
      8 / τ ≤ max (8 / τ) (3 / τ) := le_max_left _ _
      _ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) := le_max_right _ _
      _ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) + 1 :=
        le_add_of_nonneg_right (by norm_num)
  have hC3 : 3 / τ ≤ C := by
    dsimp [C]
    calc
      3 / τ ≤ max (8 / τ) (3 / τ) := le_max_right _ _
      _ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) := le_max_right _ _
      _ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) + 1 :=
        le_add_of_nonneg_right (by norm_num)
  have hCeffBound : Ceff / τ ≤ C := by
    dsimp [C]
    calc
      Ceff / τ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) := le_max_left _ _
      _ ≤ max (Ceff / τ) (max (8 / τ) (3 / τ)) + 1 :=
        le_add_of_nonneg_right (by norm_num)
  have hτC8 : 8 ≤ τ * C := by
    calc
      8 ≤ C * τ := (div_le_iff₀ hτ).mp hC8
      _ = τ * C := by ring
  have hτC3 : 3 ≤ τ * C := by
    calc
      3 ≤ C * τ := (div_le_iff₀ hτ).mp hC3
      _ = τ * C := by ring
  have hτCeff : Ceff ≤ τ * C := by
    calc
      Ceff ≤ C * τ := (div_le_iff₀ hτ).mp hCeffBound
      _ = τ * C := by ring
  have hHeff : Ceff * m ^ ((2 : ℝ) / 3) ≤ Hbase := by
    dsimp [Hbase]
    calc
      Ceff * m ^ ((2 : ℝ) / 3) ≤ (τ * C) * m ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hτCeff (by positivity)
      _ = τ * (C * m ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ τ * ℓ := mul_le_mul_of_nonneg_left hℓ hτ.le
  have hH8 : 8 * m ^ ((2 : ℝ) / 3) ≤ Hbase := by
    dsimp [Hbase]
    calc
      8 * m ^ ((2 : ℝ) / 3) ≤ (τ * C) * m ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hτC8 (by positivity)
      _ = τ * (C * m ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ τ * ℓ := mul_le_mul_of_nonneg_left hℓ hτ.le
  have hH3 : 3 ≤ Hbase := by
    dsimp [Hbase]
    calc
      3 ≤ τ * C := hτC3
      _ = (τ * C) * 1 := by ring
      _ ≤ (τ * C) * m ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hmPow (mul_nonneg hτ.le hC.le)
      _ = τ * (C * m ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ τ * ℓ := mul_le_mul_of_nonneg_left hℓ hτ.le
  have hηrel : η₁ < η₂ := by nlinarith [hη₁, hsmall]
  have hη₂pos : 0 < η₂ := lt_trans hη₁ hηrel
  have hτη : τ < η₂ := by dsimp [τ]; linarith [hη₁]
  have hτellη₂ : τ * ℓ < η₂ * ℓ := mul_lt_mul_of_pos_right hτη hℓpos
  have h2 : 2 ≤ η₂ * ℓ := by dsimp [Hbase] at hH3; linarith
  let k0 : ℕ := Nat.ceil Hbase
  have hk0H : Hbase ≤ (k0 : ℝ) := by dsimp [k0]; exact Nat.le_ceil _
  have hk0pos : 0 < k0 := by
    have hHpos : 0 < Hbase := mul_pos hτ hℓpos
    have h := Nat.one_le_ceil_iff.mpr hHpos
    simpa [k0] using h
  have hk0three : 3 ≤ k0 := by
    have hlt : (2 : ℝ) < Hbase := by dsimp [Hbase]; linarith [hH3]
    have h := Nat.add_one_le_ceil_iff.mpr hlt
    simpa [k0] using h
  let SXset : Set (Plane 3) := {P | Hbase ≤ (effectiveSize X P : ℝ)}
  let SYset : Set (Plane 3) := {P | Hbase ≤ (effectiveSize Y P : ℝ)}
  have hSX : FiniteCardBound SXset (Keff * m ^ 2 / Hbase ^ 2) := by
    simpa [SXset] using hEff X m Hbase hm hXm hHeff
  have hSY : FiniteCardBound SYset (Keff * m ^ 2 / Hbase ^ 2) := by
    simpa [SYset] using hEff Y m Hbase hm hYm hHeff
  let SX : Finset (Plane 3) := hSX.1.toFinset
  let SY : Finset (Plane 3) := hSY.1.toFinset
  have hsumX := aux1222_effective_plane_power_sum_bound Ceff Keff hKeff hEff X m Hbase
    hm hXm hHeff SX (by
      intro P hP
      exact (hSX.1.mem_toFinset).1 hP) k0 rfl hk0pos
  have hsumY := aux1222_effective_plane_power_sum_bound Ceff Keff hKeff hEff Y m Hbase
    hm hYm hHeff SY (by
      intro P hP
      exact (hSY.1.mem_toFinset).1 hP) k0 rfl hk0pos
  let G : Set (Motion 3) := {g | g ∈ motionBucket X Y ℓ ∧
    nonLineType η₁ ℓ X Y g ∧ planarType η₂ ℓ X Y g}
  have hGsubset : G ⊆ {g : Motion 3 | ¬ Collinear ℝ (matchPoints X Y g : Set (E 3))} := by
    intro g hg hcol
    rcases hg.2.2 with ⟨P, hOcc⟩
    have hnot := aux1222_plane_matches_not_collinear X Y P η₁ η₂ ℓ g hη₁ hηrel hℓpos h2
      hOcc hg.2.1
    have hsub : (pointsOn (matchPoints X Y g) P : Set (E 3)) ⊆
        (matchPoints X Y g : Set (E 3)) := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    exact hnot (Collinear.subset hsub hcol)
  have hGfinite : G.Finite := (spatial_motions_finite X Y).subset hGsubset
  change (G.Finite ∧ ((G.ncard : ℝ) ≤ K * m ^ 4 / ℓ ^ 3))
  constructor
  · exact hGfinite
  ·
      let Gfin : Finset (Motion 3) := hGfinite.toFinset
      let G' := Gfin.attach
      have hmemG (g : {g // g ∈ Gfin}) : g.1 ∈ G :=
        (hGfinite.mem_toFinset (a := g.1)).mp g.2
      have hplanarMem (g : {g // g ∈ Gfin}) : planarType η₂ ℓ X Y g.1 :=
        (hmemG g).2.2
      let sourcePlane (g : {g // g ∈ Gfin}) : Plane 3 := Classical.choose (hplanarMem g)
      have hsourceOcc (g : {g // g ∈ Gfin}) :
          η₂ * ℓ ≤ (pointsOn (matchPoints X Y g.1) (sourcePlane g)).card :=
        Classical.choose_spec (hplanarMem g)
      let targetPlane (g : {g // g ∈ Gfin}) : Plane 3 := aux1222_planeImage (sourcePlane g) g.1
      let φ : {g // g ∈ Gfin} → Plane 3 × Plane 3 := fun g => (sourcePlane g, targetPlane g)
      let F : Finset (Plane 3 × Plane 3) := SX.product SY
      have hmap : ∀ g ∈ G', φ g ∈ F := by
        intro g hg
        have hgG := hmemG g
        have hsizes := aux1222_planar_witness_effective_sizes η₁ η₂ ℓ hηrel hℓpos X Y g.1
          (sourcePlane g) (hsourceOcc g) hgG.2.1
        have hXNat : k0 ≤ effectiveSize X (sourcePlane g) := by
          simpa [k0, Hbase, τ] using hsizes.1
        have hYNat : k0 ≤ effectiveSize Y (targetPlane g) := by
          simpa [targetPlane, k0, Hbase, τ] using hsizes.2
        have hXBase : Hbase ≤ (effectiveSize X (sourcePlane g) : ℝ) := by
          calc
            Hbase ≤ (k0 : ℝ) := hk0H
            _ ≤ (effectiveSize X (sourcePlane g) : ℝ) := by exact_mod_cast hXNat
        have hYBase : Hbase ≤ (effectiveSize Y (targetPlane g) : ℝ) := by
          calc
            Hbase ≤ (k0 : ℝ) := hk0H
            _ ≤ (effectiveSize Y (targetPlane g) : ℝ) := by exact_mod_cast hYNat
        exact Finset.mem_product.mpr
          ⟨(hSX.1.mem_toFinset).2 hXBase, (hSY.1.mem_toFinset).2 hYBase⟩
      let wX : Plane 3 → ℝ := fun P => (effectiveSize X P : ℝ) ^ ((3 : ℝ) / 2)
      let wY : Plane 3 → ℝ := fun P => (effectiveSize Y P : ℝ) ^ ((3 : ℝ) / 2)
      let Acoef : ℝ := 2 * Cplan / (k0 : ℝ) ^ 2
      let pairWeight : Plane 3 × Plane 3 → ℝ := fun PQ => Acoef * wX PQ.1 * wY PQ.2
      have hPairWeight (P Q : Plane 3) :
          pairWeight (P, Q) = Acoef * wX P * wY Q := rfl
      have hFiber (pq : Plane 3 × Plane 3) (hpq : pq ∈ F) :
          ((G'.filter (fun g => φ g = pq)).card : ℝ) ≤ pairWeight pq := by
        rcases pq with ⟨P, Q⟩
        rcases Finset.mem_product.mp hpq with ⟨hPmem, hQmem⟩
        let l := aux1222_richestLineOf X P
        let l' := aux1222_richestLineOf Y Q
        have hPbase : Hbase ≤ (effectiveSize X P : ℝ) := (hSX.1.mem_toFinset).1 hPmem
        have hQbase : Hbase ≤ (effectiveSize Y Q : ℝ) := (hSY.1.mem_toFinset).1 hQmem
        have hU : k0 ≤ (aux1222_planeReducedCoordinates X P l).card := by
          change k0 ≤ (aux1222_planeReducedCoordinates X P (aux1222_richestLineOf X P)).card
          rw [aux1222_planeReducedCoordinates_effective_card]
          simpa [k0] using (Nat.ceil_le.mpr hPbase)
        have hV : k0 ≤ (aux1222_planeReducedCoordinates Y Q l').card := by
          change k0 ≤ (aux1222_planeReducedCoordinates Y Q (aux1222_richestLineOf Y Q)).card
          rw [aux1222_planeReducedCoordinates_effective_card]
          simpa [k0] using (Nat.ceil_le.mpr hQbase)
        let PairSet : Set (Motion 3) := {g |
          P.1.map g.toAffineIsometry.toAffineMap = Q.1 ∧
          η₂ * ℓ ≤ (pointsOn (matchPoints X Y g) P).card ∧
          nonLineType η₁ ℓ X Y g ∧
          k0 ≤ matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') g}
        have hPair : FiniteCardBound PairSet
            (2 * Cplan *
              (((aux1222_planeReducedCoordinates X P l).card : ℝ) *
                ((aux1222_planeReducedCoordinates Y Q l').card : ℝ)) ^ ((3 : ℝ) / 2) /
              (k0 : ℝ) ^ 2) := by
          simpa [PairSet] using
            (aux1222_planar_pair_motion_bound Cplan hPlanar η₁ η₂ ℓ hη₁ hηrel hℓpos h2
              k0 hk0three X Y P Q l l' hU hV)
        have hPairBound := hPair.2
        rw [Set.ncard_eq_toFinset_card PairSet hPair.1] at hPairBound
        have hPairBoundEff : (hPair.1.toFinset.card : ℝ) ≤ pairWeight (P, Q) := by
          calc
            _ ≤ 2 * Cplan *
                ((effectiveSize X P : ℝ) * (effectiveSize Y Q : ℝ)) ^ ((3 : ℝ) / 2) /
                  (k0 : ℝ) ^ 2 := by
                    simpa [l, l', aux1222_planeReducedCoordinates_effective_card] using hPairBound
          _ = pairWeight (P, Q) := by
              dsimp [pairWeight, Acoef, wX, wY]
              rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
              ring
        let T := G'.filter (fun g => φ g = (P, Q))
        let Timg := T.image (fun g : {g // g ∈ Gfin} => g.1)
        have hvalinj : Function.Injective (fun g : {g // g ∈ Gfin} => g.1) := by
          intro a b hab
          exact Subtype.ext hab
        have hTimgSub : Timg ⊆ hPair.1.toFinset := by
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨z, hz, rfl⟩
          have hzphi : φ z = (P, Q) := (Finset.mem_filter.mp hz).2
          have hzG := hmemG z
          have hPof : sourcePlane z = P := congrArg Prod.fst hzphi
          have hQof : targetPlane z = Q := congrArg Prod.snd hzphi
          have hocc : η₂ * ℓ ≤ (pointsOn (matchPoints X Y z.1) P).card := by
            simpa [hPof] using hsourceOcc z
          have hmapPQ : P.1.map z.1.toAffineIsometry.toAffineMap = Q.1 := by
            calc
              P.1.map z.1.toAffineIsometry.toAffineMap =
                  (sourcePlane z).1.map z.1.toAffineIsometry.toAffineMap := by rw [hPof]
              _ = (aux1222_planeImage (sourcePlane z) z.1).1 := rfl
              _ = Q.1 := congrArg Subtype.val hQof
          have hred := aux1222_reduced_plane_matches_lower η₁ η₂ ℓ X Y P Q z.1 hηrel hℓpos
            hmapPQ hocc hzG.2.1 l l'
            (aux1222_richestLineOf_spec X P).1 (aux1222_richestLineOf_spec Y Q).1
          have hcount : k0 ≤
              matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') z.1 := by
            simpa [k0, Hbase, τ] using hred
          have hPairMem : z.1 ∈ PairSet := by
            change P.1.map z.1.toAffineIsometry.toAffineMap = Q.1 ∧
              η₂ * ℓ ≤ (pointsOn (matchPoints X Y z.1) P).card ∧
              nonLineType η₁ ℓ X Y z.1 ∧
              k0 ≤ matchCount (aux1222_planeReducedPoints X P l) (aux1222_planeReducedPoints Y Q l') z.1
            exact ⟨hmapPQ, hocc, hzG.2.1, hcount⟩
          exact (hPair.1.mem_toFinset).2 hPairMem
        have hTcard : T.card ≤ hPair.1.toFinset.card := by
          calc
            T.card = Timg.card := (Finset.card_image_of_injective T hvalinj).symm
            _ ≤ hPair.1.toFinset.card := Finset.card_le_card hTimgSub
        calc
          (T.card : ℝ) ≤ (hPair.1.toFinset.card : ℝ) := by exact_mod_cast hTcard
          _ ≤ pairWeight (P, Q) := hPairBoundEff
      have hsumNat := Finset.card_eq_sum_card_fiberwise hmap
      have hsumReal : (G'.card : ℝ) =
          ∑ pq ∈ F, ((G'.filter (fun g => φ g = pq)).card : ℝ) := by
        exact_mod_cast hsumNat
      have hsumFibers :
          (∑ pq ∈ F, ((G'.filter (fun g => φ g = pq)).card : ℝ)) ≤
            ∑ pq ∈ F, pairWeight pq := by
        apply Finset.sum_le_sum
        intro pq hpq
        exact hFiber pq hpq
      have hGcardR : (G.ncard : ℝ) = (G'.card : ℝ) := by
        rw [Set.ncard_eq_toFinset_card G hGfinite]
        change (Gfin.card : ℝ) = (Gfin.attach.card : ℝ)
        simp [G']
      have hpairWeightSum :
          (∑ pq ∈ F, pairWeight pq) =
            Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) := by
        calc
          (∑ pq ∈ F, pairWeight pq) =
              ∑ P ∈ SX, ∑ Q ∈ SY, pairWeight (P, Q) := by
                simpa [F] using (Finset.sum_product SX SY pairWeight)
          _ = ∑ P ∈ SX, ∑ Q ∈ SY, Acoef * wX P * wY Q := by
                apply Finset.sum_congr rfl
                intro P hP
                apply Finset.sum_congr rfl
                intro Q hQ
                exact hPairWeight P Q
          _ = ∑ P ∈ SX, (Acoef * wX P) * (∑ Q ∈ SY, wY Q) := by
                apply Finset.sum_congr rfl
                intro P hP
                rw [← Finset.mul_sum]
          _ = Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hGcard : (G.ncard : ℝ) ≤
          Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) := by
        calc
          (G.ncard : ℝ) = (G'.card : ℝ) := hGcardR
          _ = ∑ pq ∈ F, ((G'.filter (fun g => φ g = pq)).card : ℝ) := hsumReal
          _ ≤ ∑ pq ∈ F, pairWeight pq := hsumFibers
          _ = Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) := hpairWeightSum
      let W : ℝ := 16 * Keff * m ^ 2 * (k0 : ℝ) ^ (-(1 / 2 : ℝ))
      have hsumX' : (∑ P ∈ SX, wX P) ≤ W := by simpa [wX, W] using hsumX
      have hsumY' : (∑ Q ∈ SY, wY Q) ≤ W := by simpa [wY, W] using hsumY
      have hsumYnonneg : 0 ≤ ∑ Q ∈ SY, wY Q := by
        apply Finset.sum_nonneg
        intro Q hQ
        positivity
      have hWnonneg : 0 ≤ W := by dsimp [W]; positivity
      have hAcoef : 0 ≤ Acoef := by dsimp [Acoef]; positivity
      have hproduct :
          (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) ≤ W * W :=
        mul_le_mul hsumX' hsumY' hsumYnonneg hWnonneg
      have hHpos : 0 < Hbase := mul_pos hτ hℓpos
      have hkposR : 0 < (k0 : ℝ) := by exact_mod_cast hk0pos
      have hcube : Hbase ^ 3 ≤ (k0 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hHpos.le hk0H 3
      have hrecip : 1 / (k0 : ℝ) ^ 3 ≤ 1 / Hbase ^ 3 := by
        rw [div_le_div_iff₀ (by positivity : 0 < (k0 : ℝ) ^ 3)
          (by positivity : 0 < Hbase ^ 3)]
        nlinarith
      have hKcoeff : 512 * Cplan * Keff ^ 2 / τ ^ 3 ≤ K := by
        dsimp [K]
        exact le_add_of_nonneg_right (by norm_num)
      have hcoeff : 0 ≤ 512 * Cplan * Keff ^ 2 * m ^ 4 := by
        positivity
      exact calc
        (G.ncard : ℝ) ≤ Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) := hGcard
        _ ≤ Acoef * W * W := by
          calc
            Acoef * (∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q) =
                Acoef * ((∑ P ∈ SX, wX P) * (∑ Q ∈ SY, wY Q)) := by ring
            _ ≤ Acoef * (W * W) := mul_le_mul_of_nonneg_left hproduct hAcoef
            _ = Acoef * W * W := by ring
        _ = 512 * Cplan * Keff ^ 2 * m ^ 4 / (k0 : ℝ) ^ 3 := by
          have hkposR : 0 < (k0 : ℝ) := by exact_mod_cast hk0pos
          have hInvSq : ((k0 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (k0 : ℝ) := by
            have hroot : (k0 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (k0 : ℝ))⁻¹ := by
              rw [show -(1 / 2 : ℝ) = -((1 / 2 : ℝ)) by ring,
                Real.rpow_neg (le_of_lt hkposR), ← Real.sqrt_eq_rpow]
            rw [hroot, inv_pow, Real.sq_sqrt hkposR.le]
            simp [div_eq_mul_inv]
          dsimp [Acoef, W]
          have haux :
              (16 * Keff * m ^ 2 * (k0 : ℝ) ^ (-(1 / 2 : ℝ))) *
                (16 * Keff * m ^ 2 * (k0 : ℝ) ^ (-(1 / 2 : ℝ))) =
              256 * Keff ^ 2 * m ^ 4 * ((k0 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
          rw [mul_assoc, haux, hInvSq]
          field_simp [ne_of_gt hkposR]
          <;> ring
        _ ≤ 512 * Cplan * Keff ^ 2 * m ^ 4 / Hbase ^ 3 := by
          calc
            512 * Cplan * Keff ^ 2 * m ^ 4 / (k0 : ℝ) ^ 3 =
                (512 * Cplan * Keff ^ 2 * m ^ 4) * ((k0 : ℝ) ^ 3)⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ (512 * Cplan * Keff ^ 2 * m ^ 4) * (Hbase ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hrecip) hcoeff
            _ = 512 * Cplan * Keff ^ 2 * m ^ 4 / Hbase ^ 3 := by rw [div_eq_mul_inv]
        _ = (512 * Cplan * Keff ^ 2 / τ ^ 3) * m ^ 4 / ℓ ^ 3 := by
          dsimp [Hbase]
          field_simp [ne_of_gt hτ, ne_of_gt hℓpos]
          <;> ring
        _ ≤ K * m ^ 4 / ℓ ^ 3 := by
          calc
            (512 * Cplan * Keff ^ 2 / τ ^ 3) * m ^ 4 / ℓ ^ 3 =
                (512 * Cplan * Keff ^ 2 / τ ^ 3) * (m ^ 4 / ℓ ^ 3) := by ring
            _ ≤ K * (m ^ 4 / ℓ ^ 3) :=
              mul_le_mul_of_nonneg_right hKcoeff (by positivity)
            _ = K * m ^ 4 / ℓ ^ 3 := by ring
theorem mot_local : ∃ η C K : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < K ∧
    ∀ (X Y : Finset (E 3)) (m ℓ : ℝ), 1 ≤ m → (X.card : ℝ) ≤ m →
      (Y.card : ℝ) ≤ m → C * m ^ ((2 : ℝ) / 3) ≤ ℓ →
      FiniteCardBound {g : Motion 3 | g ∈ motionBucket X Y ℓ ∧ nonLineType η ℓ X Y g}
        (K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2)) := by
  obtain ⟨η₁, η₂, Cg, Kg, hη₁, hη₂, hrel, hη₂lt, hCg, hKg, hgeneral⟩ :=
    general_motion_bound
  have hsmall : 2 * η₁ < η₂ := by
    have hη₂pos : 0 < η₂ := hη₂
    nlinarith
  have hη₁lt : η₁ < 1 := by nlinarith [hrel, hη₂lt]
  obtain ⟨Cp, Kp, hCp, hKp, hplanar⟩ :=
    planar_type_motion_bound η₁ η₂ hη₁ hη₂lt hsmall
  let C : ℝ := Cg + Cp + 1
  let K : ℝ := Kg + Kp
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hCgeCg : Cg ≤ C := by dsimp [C]; linarith
  have hCgeCp : Cp ≤ C := by dsimp [C]; linarith
  have hCgeOne : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨η₁, C, K, hη₁, hη₁lt, hCpos, hKpos, ?_⟩
  intro X Y m ℓ hm hXm hYm hℓ
  let A : Set (Motion 3) := {g | g ∈ motionBucket X Y ℓ ∧
    nonLineType η₁ ℓ X Y g ∧ ¬ planarType η₂ ℓ X Y g}
  let B : Set (Motion 3) := {g | g ∈ motionBucket X Y ℓ ∧
    nonLineType η₁ ℓ X Y g ∧ planarType η₂ ℓ X Y g}
  let T : Set (Motion 3) := {g | g ∈ motionBucket X Y ℓ ∧ nonLineType η₁ ℓ X Y g}
  have hℓg : Cg * m ^ ((2 : ℝ) / 3) ≤ ℓ := by
    calc
      Cg * m ^ ((2 : ℝ) / 3) ≤ C * m ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hCgeCg (by positivity)
      _ ≤ ℓ := hℓ
  have hℓp : Cp * m ^ ((2 : ℝ) / 3) ≤ ℓ := by
    calc
      Cp * m ^ ((2 : ℝ) / 3) ≤ C * m ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hCgeCp (by positivity)
      _ ≤ ℓ := hℓ
  have hA := hgeneral X Y m ℓ (by linarith) hXm hYm hℓg
  have hB := hplanar X Y m ℓ (by linarith) hXm hYm hℓp
  change A.Finite ∧ (A.ncard : ℝ) ≤ Kg * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) at hA
  change B.Finite ∧ (B.ncard : ℝ) ≤ Kp * m ^ 4 / ℓ ^ 3 at hB
  have hℓpos : 0 < ℓ := by
    have hmpos : 0 < m := by linarith
    have hpowpos : 0 < m ^ ((2 : ℝ) / 3) := by positivity
    have := mul_pos hCpos hpowpos
    linarith
  have hmpos : 0 < m := by linarith
  have hbase : m ^ ((2 : ℝ) / 3) ≤ ℓ := by
    have hpowpos : 0 < m ^ ((2 : ℝ) / 3) := by positivity
    calc
      m ^ ((2 : ℝ) / 3) ≤ C * m ^ ((2 : ℝ) / 3) := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hCgeOne (le_of_lt hpowpos))
      _ ≤ ℓ := hℓ
  have hpow : m ≤ ℓ ^ ((3 : ℝ) / 2) := by
    have hmono := Real.rpow_le_rpow (by positivity : 0 ≤ m ^ ((2 : ℝ) / 3))
      hbase (by norm_num : 0 ≤ (3 : ℝ) / 2)
    have hleft : (m ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = m := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ m)]
      norm_num
    rw [← hleft]
    exact hmono
  have hpowSq : (ℓ ^ ((3 : ℝ) / 2)) ^ 2 = ℓ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ ℓ)]
    norm_num
  have hfrac : m ^ 4 / ℓ ^ 3 ≤ m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by
    rw [div_le_div_iff₀ (by positivity : 0 < ℓ ^ 3)
      (by positivity : 0 < ℓ ^ ((3 : ℝ) / 2))]
    have hmul : m * ℓ ^ ((3 : ℝ) / 2) ≤
        ℓ ^ ((3 : ℝ) / 2) * ℓ ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    calc
      m ^ 4 * ℓ ^ ((3 : ℝ) / 2) = m ^ 3 * (m * ℓ ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ m ^ 3 * ((ℓ ^ ((3 : ℝ) / 2)) ^ 2) := by
        simpa only [pow_two] using (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ m ^ 3))
      _ = m ^ 3 * ℓ ^ 3 := by rw [hpowSq]
  have hB' : (B.ncard : ℝ) ≤ Kp * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by
    calc
      (B.ncard : ℝ) ≤ Kp * m ^ 4 / ℓ ^ 3 := hB.2
      _ = Kp * (m ^ 4 / ℓ ^ 3) := by ring
      _ ≤ Kp * (m ^ 3 / ℓ ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt hKp)
      _ = Kp * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by ring
  have hsplit : T = A ∪ B := by
    ext g
    simp only [T, A, B, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hb, hn⟩
      by_cases hp : planarType η₂ ℓ X Y g
      · exact Or.inr ⟨hb, hn, hp⟩
      · exact Or.inl ⟨hb, hn, hp⟩
    · rintro (⟨hb, hn, _⟩ | ⟨hb, hn, _⟩)
      · exact ⟨hb, hn⟩
      · exact ⟨hb, hn⟩
  refine ⟨?_, ?_⟩
  · change T.Finite
    rw [hsplit]
    exact hA.1.union hB.1
  · have hcard : (T.ncard : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
      rw [hsplit]
      exact_mod_cast (Set.ncard_union_le A B)
    change (T.ncard : ℝ) ≤ K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2)
    calc
      (T.ncard : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := hcard
      _ ≤ Kg * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) +
          Kp * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := add_le_add hA.2 hB'
      _ = K * m ^ 3 / ℓ ^ ((3 : ℝ) / 2) := by dsimp [K]; ring
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.LocalNonlineMass
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem local_nonline_mass_sum (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (η K m b : ℝ) (hK : 0 ≤ K) (hm : 0 ≤ m) (hb : 0 < b)
    (hCount : ∀ ℓ : ℝ,b ≤ ℓ →
      FiniteCardBound {g : Motion 3 | g ∈ motionBucket X Y ℓ ∧ nonLineType η ℓ X Y g}
        (K*m^3/ℓ^((3:ℝ)/2))) :
    (∑ g ∈ G,if b ≤ (matchCount X Y g:ℝ) ∧
      nonLineType η (b*(2:ℝ)^(dyadicLocalLevel b (matchCount X Y g) hb)) X Y g
      then (matchCount X Y g:ℝ) else 0) ≤
      2*K*m^3/(Real.sqrt b*(1-(2:ℝ)^((-1:ℝ)/2))) := by
  have h := dyadic_local_mass_bound G (fun g => (matchCount X Y g:ℝ))
    (fun g j => nonLineType η (b*(2:ℝ)^j) X Y g) b (K*m^3) hb (by positivity) ?_
  · convert h using 1 <;> ring
  · intro j
    let ℓ := b*(2:ℝ)^j
    have hℓ : b ≤ ℓ := le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
    have hc := hCount ℓ hℓ
    let A := G.filter (fun g => ℓ ≤ (matchCount X Y g:ℝ) ∧ (matchCount X Y g:ℝ) < 2*ℓ ∧ nonLineType η ℓ X Y g)
    have hsub : (A:Set (Motion 3)) ⊆ {g : Motion 3 | g ∈ motionBucket X Y ℓ ∧ nonLineType η ℓ X Y g} := by
      intro g hg
      obtain ⟨hgG,hlo,hhi,hη⟩ := Finset.mem_filter.mp hg
      exact ⟨⟨hlo,hhi⟩,hη⟩
    exact (Nat.cast_le.mpr (finset_card_le_ncard A _ hc.1 hsub)).trans hc.2
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.AmbientRichLines
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def motionImageLine (g : Motion 3) (l : Line 3) : Line 3 := by
  refine ⟨l.1.map g.toAffineEquiv,?_,?_⟩
  · obtain ⟨x,hx⟩ := l.2.1
    exact ⟨g x,Set.mem_image_of_mem g hx⟩
  · rw [AffineSubspace.map_direction]
    exact (g.toAffineEquiv.linear.finrank_map_eq l.1.direction).trans l.2.2
@[simp] theorem motionImageLine_maps (g : Motion 3) (l : Line 3) : mapsLine g l (motionImageLine g l) := by
  rfl
theorem ambient_rich_line_list (X : Finset (E 3)) (N q C : ℝ)
    (hN : 1 ≤ N) (hX : (X.card:ℝ) ≤ N) (hq : 1 < q) (hQ : N ≤ q^2) (hC : 0 < C)
    (hRich : ∀ j : ℕ,2 ≤ j → FiniteCardBound (richLines X j)
      (C*((X.card:ℝ)^2/(j:ℝ)^3+(X.card:ℝ)/j))) :
    ∃ L : Finset (Line 3),(∀ l : Line 3,l ∈ L ↔ q ≤ ((pointsOn X l).card:ℝ)) ∧
      (L.card:ℝ) ≤ 2*C*N/q := by
  let j := ⌈q⌉₊
  have hj : q ≤ (j:ℝ) := Nat.le_ceil q
  have hj2 : 2 ≤ j := by
    by_contra hnot
    have hle : (j:ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    linarith
  have hc := hRich j hj2
  let L := hc.1.toFinset
  have hmem : ∀ l : Line 3,l ∈ L ↔ q ≤ ((pointsOn X l).card:ℝ) := by
    intro l
    rw [hc.1.mem_toFinset]
    change (j:ℝ) ≤ ((pointsOn X l).card:ℝ) ↔ _
    rw [Nat.cast_le]
    exact Nat.ceil_le
  refine ⟨L,hmem,?_⟩
  have hcard : (L.card:ℝ) ≤ C*((X.card:ℝ)^2/(j:ℝ)^3+(X.card:ℝ)/j) := by
    rw [← Set.ncard_eq_toFinset_card (richLines X j) hc.1]
    exact hc.2
  have hqpos : 0 < q := by linarith
  have hnpos : 0 < N := by linarith
  have hterm : N^2/q^3 ≤ N/q := by
    calc
      _ = (N/q)*(N/q^2) := by field_simp <;> ring
      _ ≤ (N/q)*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity : (0:ℝ) < q^2)).mpr hQ) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ C*((X.card:ℝ)^2/(j:ℝ)^3+(X.card:ℝ)/j) := hcard
    _ ≤ C*(N^2/q^3+N/q) := by gcongr
    _ ≤ C*(N/q+N/q) := mul_le_mul_of_nonneg_left (add_le_add hterm le_rfl) hC.le
    _ = _ := by ring
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MotionFiniteness
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem collinear_cloud_line (S : Finset (E 3)) (hcard : 2 ≤ S.card)
    (hS : Collinear ℝ (S:Set (E 3))) : ∃ l : Line 3,(S:Set (E 3)) ⊆ l.1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let H := affineSpan ℝ (S:Set (E 3))
  have hxH : x ∈ H := mem_affineSpan ℝ hx
  have hyH : y ∈ H := mem_affineSpan ℝ hy
  have hv : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hspan : ℝ ∙ (y-x) ≤ H.direction := (Submodule.span_singleton_le_iff_mem (y-x) H.direction).mpr (H.vsub_mem_direction hyH hxH)
  have hdimlow : 1 ≤ Module.finrank ℝ H.direction := by
    have hd := Submodule.finrank_mono hspan
    rwa [finrank_span_singleton hv] at hd
  have hdimhigh : Module.finrank ℝ H.direction ≤ 1 := by
    rw [direction_affineSpan]
    exact hS.finrank_le_one
  refine ⟨⟨H,⟨⟨x,hxH⟩,by omega⟩⟩,?_⟩
  exact subset_affineSpan ℝ _
theorem large_match_not_collinear (X Y : Finset (E 3)) (g : Motion 3) (H k : ℝ)
    (hH : 1 ≤ H) (hcap : cloudLineCap X H) (hk : H < k) (hmatch : k ≤ (matchCount X Y g:ℝ)) :
    ¬Collinear ℝ (matchPoints X Y g:Set (E 3)) := by
  intro hcol
  have hcard : 2 ≤ (matchPoints X Y g).card := by
    have hm : (1:ℝ) < (matchPoints X Y g).card := lt_of_le_of_lt hH (hk.trans_le hmatch)
    have hn : 1 < (matchPoints X Y g).card := by exact_mod_cast hm
    omega
  obtain ⟨l,hl⟩ := collinear_cloud_line _ hcard hcol
  have hsub : matchPoints X Y g ⊆ pointsOn X l := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hl hx⟩
  have hc : (matchCount X Y g:ℝ) ≤ H := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcap l)
  linarith
theorem motion_bucket_finite_of_line_cap (X Y : Finset (E 3)) (H k : ℝ)
    (hH : 1 ≤ H) (hcap : cloudLineCap X H) (hk : H < k) : (motionBucket X Y k).Finite := by
  apply (spatial_motions_finite X Y).subset
  intro g hg
  exact large_match_not_collinear X Y g H k hH hcap hk hg.1
end DistinctDistances.TrackC
end
end
