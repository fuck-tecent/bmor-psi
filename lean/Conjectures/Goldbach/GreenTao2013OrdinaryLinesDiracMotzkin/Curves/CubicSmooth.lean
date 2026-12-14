import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSmoothBase

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

private lemma weierstrass_three_torsion_le_nine (a b d : ℝ) :
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    ∀ (h0 : W.Point) (S : Finset W.Point),
      (∀ h ∈ S, 3 • h + h0 = 0) → S.card ≤ 9 := by
  classical
  intro W h0 S hS
  by_cases hne : S.Nonempty
  · obtain ⟨h1, hh1⟩ := hne
    let S' : Finset W.Point := S.image (fun h => h - h1)
    have hcard_eq : S'.card = S.card :=
      Finset.card_image_of_injective S (fun _ _ h => sub_left_injective h)
    have h3 : ∀ u ∈ S', 3 • u = 0 := by
      intro u hu
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
      have h1eq : 3 • h = 3 • h1 := add_right_cancel ((hS h hh).trans (hS h1 hh1).symm)
      rw [show 3 • (h - h1) = 3 • h - 3 • h1 by abel, h1eq, sub_self]
    let Saff : Finset W.Point := S'.erase 0
    have hS'_le : S'.card ≤ Saff.card + 1 := by
      dsimp only [Saff]
      by_cases h0m : (0 : W.Point) ∈ S'
      · rw [Finset.card_erase_of_mem h0m]; omega
      · rw [Finset.erase_eq_of_notMem h0m]; omega
    let P4 : ℝ[X] :=
      C 3 * X ^ 4 + C (4 * a) * X ^ 3 + C (6 * b) * X ^ 2 + C (12 * d) * X + C (4 * a * d - b ^ 2)
    have hP4_ne : P4 ≠ 0 := by
      intro h0P
      have hc := congrArg (fun p : ℝ[X] => p.coeff 4) h0P
      simp only [P4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
      norm_num at hc
    have hP4_deg : P4.natDegree ≤ 4 := by
      refine natDegree_add_le_of_degree_le ?_ (by rw [natDegree_C]; omega)
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_le _ _) (by simp))
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
      refine natDegree_add_le_of_degree_le
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
    let T : Finset ℝ := Saff.image (fun u => match u with | .zero => 0 | .some x _ _ => x)
    have hSaff_mem : ∀ u ∈ Saff, ∃ x y h, u = .some x y h ∧ x ∈ T := by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      cases u with
      | zero => exact (hu0 rfl).elim
      | some x y h => exact ⟨x, y, h, rfl, Finset.mem_image.mpr ⟨.some x y h, hu, rfl⟩⟩
    have hT_roots : ∀ x ∈ T, P4.eval x = 0 := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      have hu3 : 3 • u = 0 := h3 u (Finset.mem_erase.mp hu).2
      cases u with
      | zero => exact (hu0 rfl).elim
      | some x y h =>
        dsimp only
        have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + d := by
          have := (WeierstrassCurve.Affine.equation_iff x y).mp h.1; simp [W] at this; linarith
        have hy0 : y ≠ 0 := by
          intro hy
          have hneg : -(WeierstrassCurve.Affine.Point.some x y h) = .some x y h := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp [WeierstrassCurve.Affine.negY, W, hy]
          have h2 : (WeierstrassCurve.Affine.Point.some x y h) + .some x y h = 0 := by
            calc (WeierstrassCurve.Affine.Point.some x y h) + .some x y h
                = -(.some x y h) + .some x y h := by rw [hneg]
              _ = 0 := neg_add_cancel _
          have h3eq : 3 • (WeierstrassCurve.Affine.Point.some x y h) = .some x y h := by
            calc 3 • (WeierstrassCurve.Affine.Point.some x y h)
                = (.some x y h + .some x y h) + .some x y h := by abel
              _ = .some x y h := by rw [h2, zero_add]
          exact hu0 (h3eq.symm.trans hu3)
        have hy_ne_neg : y ≠ -y := fun hny => hy0 (by linarith)
        have hyne : y ≠ W.negY x y := by
          simp only [WeierstrassCurve.Affine.negY, W]; intro hny; simp at hny; exact hy_ne_neg hny
        have h2eq : (WeierstrassCurve.Affine.Point.some x y h) + .some x y h = -(.some x y h) := by
          have : (2 • (WeierstrassCurve.Affine.Point.some x y h)) + .some x y h = 0 := by
            rw [show (2 • (WeierstrassCurve.Affine.Point.some x y h)) + .some x y h =
              3 • (.some x y h) by abel]; exact hu3
          rw [two_smul] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne,
          WeierstrassCurve.Affine.Point.neg_some] at h2eq
        simp only [WeierstrassCurve.Affine.Point.some.injEq] at h2eq
        have hx_eq : W.addX x x (W.slope x x y y) = x := h2eq.1
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
          ↓reduceIte, WeierstrassCurve.Affine.negY, W] at hx_eq
        simp [hy_ne_neg] at hx_eq
        have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy0
        have hmul : (3 * x ^ 2 + 2 * a * x + b) ^ 2 = 4 * (3 * x + a) * y ^ 2 := by
          have hsq : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 = 3 * x + a := by
            have hyy : y + y = 2 * y := by ring
            rw [hyy] at hx_eq; linarith
          field_simp [h2y] at hsq
          linarith
        simp only [P4, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [heq] at hmul
        linarith
    have hT_card : T.card ≤ 4 := card_finset_roots_le hP4_ne hP4_deg T hT_roots
    have hSaff_card : Saff.card ≤ 8 :=
      le_trans (card_affine_fiber_le_two W rfl rfl Saff T hSaff_mem) (by omega)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma weierstrass_polar_eq (a b d : ℝ) (p : RP2) :
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    ∀ (x y : ℝ) (h : W.Nonsingular x y),
      let u : W.Point := .some x y h
      u ≠ -(2 • u) →
      incident p (join (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d (-(2 • u)))) →
      (-(repVec p).2.2) * x ^ 3 + (3 * (repVec p).1) * x ^ 2 +
        (2 * a * (repVec p).1 + b * (repVec p).2.2) * x +
        (b * (repVec p).1 + 2 * d * (repVec p).2.2) =
        2 * (repVec p).2.1 * y := by
  classical
  intro W x y h u hne hinc
  set px := (repVec p).1
  set py := (repVec p).2.1
  set pz := (repVec p).2.2
  have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + d := by
    have := (WeierstrassCurve.Affine.equation_iff x y).mp h.1; simp [W] at this; linarith
  by_cases hy0 : y = 0
  · have hneg : -u = u := by
      dsimp only [u]; rw [WeierstrassCurve.Affine.Point.neg_some]
      simp [WeierstrassCurve.Affine.negY, W, hy0]
    have h20 : -(2 • u) = 0 := by
      have : u + u = 0 := by
        calc u + u = -u + u := by rw [hneg]
          _ = 0 := neg_add_cancel u
      rw [two_smul, this, neg_zero]
    rw [h20] at hinc
    have hne0 : weierstrassToRP2 a b d u ≠ weierstrassToRP2 a b d 0 := by
      dsimp only [u, weierstrassToRP2]
      intro heq0; obtain ⟨c, hc, hv⟩ := (mkRP2_eq_iff _ _).mp heq0
      have := congrArg (fun v => v.2.2) hv; simp [smul3] at this; exact hc this.symm
    have hcol : collinear3 (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d 0) p :=
      ⟨join (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d 0),
        incident_join_left hne0, incident_join_right hne0, hinc⟩
    rw [← mkRP2_repVec p] at hcol
    dsimp only [u, weierstrassToRP2] at hcol hne0
    rw [collinear3_mkRP2_iff _ _ _ hne0] at hcol
    simp only [det3, dot3, cross3] at hcol
    have hpx : px = x * pz := by change (repVec p).1 = x * (repVec p).2.2; linarith
    have hf0 : x ^ 3 + a * x ^ 2 + b * x + d = 0 := by rw [hy0] at heq; linarith
    rw [hy0, hpx]
    linear_combination 2 * pz * hf0
  · have hy_ne_neg : y ≠ -y := fun hny => hy0 (by linarith)
    have hyne : y ≠ W.negY x y := by
      simp only [WeierstrassCurve.Affine.negY, W]; intro hny; simp at hny; exact hy_ne_neg hny
    obtain ⟨x2, y2, h2, h2eq⟩ : ∃ x2 y2 h2, -(2 • u) = .some x2 y2 h2 :=
      ⟨_, _, _, by
        dsimp only [u]
        rw [two_smul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne,
          WeierstrassCurve.Affine.Point.neg_some]⟩
    set L := W.slope x x y y
    have hL_def : L = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
      simp only [L, WeierstrassCurve.Affine.slope, ↓reduceIte,
        WeierstrassCurve.Affine.negY, W]
      simp [hy_ne_neg]; ring
    have hL_mul : 2 * y * L = 3 * x ^ 2 + 2 * a * x + b := by
      rw [hL_def]; field_simp [mul_ne_zero two_ne_zero hy0]
    have h2_coords : x2 = L ^ 2 - a - 2 * x ∧ y2 = y + L * (x2 - x) := by
      have h2eq' := h2eq
      dsimp only [u] at h2eq'
      rw [two_smul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne,
        WeierstrassCurve.Affine.Point.neg_some] at h2eq'
      simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, W] at h2eq'
      rcases h2eq' with ⟨hx2, hy2⟩
      have hL_eq : ({ a₁ := 0, a₂ := a, a₃ := 0, a₄ := b, a₆ := d } : WeierstrassCurve ℝ).toAffine.slope x x y y = L := rfl
      rw [hL_eq] at hx2 hy2
      simp at hx2 hy2
      refine ⟨by linarith, by rw [hx2] at hy2; linarith⟩
    have hx2ne : x2 ≠ x := by
      intro hxeq
      have hy2eq : y2 = y := by rw [h2_coords.2, hxeq]; ring
      apply hne; rw [h2eq]; dsimp only [u]; subst hxeq hy2eq; rfl
    rw [h2eq] at hinc
    have hne12 : weierstrassToRP2 a b d u ≠ weierstrassToRP2 a b d (.some x2 y2 h2) := by
      dsimp only [u, weierstrassToRP2]
      intro h0; obtain ⟨c, _, hv⟩ := (mkRP2_eq_iff _ _).mp h0
      have hc1 : c = 1 := by have := congrArg (fun v => v.2.2) hv; simp [smul3] at this; exact this.symm
      have hx : x2 = x := by have := congrArg (fun v => v.1) hv; simp [smul3, hc1] at this; exact this
      exact hx2ne hx
    have hcol : collinear3 (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d (.some x2 y2 h2)) p :=
      ⟨join (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d (.some x2 y2 h2)),
        incident_join_left hne12, incident_join_right hne12, hinc⟩
    rw [← mkRP2_repVec p] at hcol
    dsimp only [u, weierstrassToRP2] at hcol hne12
    rw [collinear3_mkRP2_iff _ _ _ hne12] at hcol
    simp only [det3, dot3, cross3] at hcol
    have hline : (x2 - x) * (L * (px - x * pz) - (py - y * pz)) = 0 := by
      change (x2 - x) * (L * ((repVec p).1 - x * (repVec p).2.2) -
        ((repVec p).2.1 - y * (repVec p).2.2)) = 0
      rw [h2_coords.2] at hcol; linear_combination -hcol
    have htan : L * (px - x * pz) - (py - y * pz) = 0 :=
      (mul_eq_zero.mp hline).resolve_left (sub_ne_zero.mpr hx2ne)
    linear_combination -(px - x * pz) * hL_mul + 2 * y * htan - 2 * pz * heq

private lemma weierstrass_dual_degree_le_six (a b d : ℝ) :
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    ∀ (p : RP2) (S : Finset W.Point),
      (∀ u ∈ S, u ≠ -(2 • u) ∧
        incident p (join (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d (-(2 • u))))) →
      S.card ≤ 6 := by
  classical
  intro W p S hS
  set px := (repVec p).1
  set py := (repVec p).2.1
  set pz := (repVec p).2.2
  have hp_ne : (px, py, pz) ≠ (0, 0, 0) := repVec_ne_zero p
  set c3 := -pz
  set c2 := 3 * px
  set c1 := 2 * a * px + b * pz
  set c0 := b * px + 2 * d * pz
  let T : Finset ℝ := S.image (fun u => match u with | .zero => 0 | .some x _ _ => x)
  have hS_aff : ∀ u ∈ S, ∃ x y h, u = .some x y h ∧ x ∈ T := by
    intro u hu
    cases u with
    | zero =>
      exfalso
      have := (hS 0 hu).1
      simp at this
    | some x y h => exact ⟨x, y, h, rfl, Finset.mem_image.mpr ⟨.some x y h, hu, rfl⟩⟩
  by_cases hpy : py = 0
  · let Q1 : ℝ[X] := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
    have hQ1_ne : Q1 ≠ 0 := by
      intro h0Q
      by_cases hpz : pz = 0
      · have hpx : px ≠ 0 := by
          intro h; apply hp_ne; exact Prod.ext h (Prod.ext hpy hpz)
        have hc := congrArg (fun q : ℝ[X] => q.coeff 2) h0Q
        simp only [Q1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
        norm_num at hc; exact hpx (by linarith)
      · have hc := congrArg (fun q : ℝ[X] => q.coeff 3) h0Q
        simp only [Q1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
        norm_num at hc; exact hpz (by linarith)
    have hQ1_deg : Q1.natDegree ≤ 3 := by
      refine natDegree_add_le_of_degree_le ?_ (by rw [natDegree_C]; omega)
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_le _ _) (by simp))
      exact natDegree_add_le_of_degree_le
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
    have hT_roots : ∀ x ∈ T, Q1.eval x = 0 := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨x0, y0, h0, rfl, _⟩ := hS_aff u hu
      dsimp only
      have hpol := weierstrass_polar_eq a b d p x0 y0 h0 (hS _ hu).1 (hS _ hu).2
      simp only [Q1, c3, c2, c1, c0, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      change (-pz) * x0 ^ 3 + (3 * px) * x0 ^ 2 + (2 * a * px + b * pz) * x0 + (b * px + 2 * d * pz) =
        2 * py * y0 at hpol
      rw [hpy] at hpol; linarith
    have hT_card : T.card ≤ 3 := card_finset_roots_le hQ1_ne hQ1_deg T hT_roots
    exact le_trans (card_affine_fiber_le_two W rfl rfl S T hS_aff) (by omega)
  · let P6 : ℝ[X] :=
      C (c3 ^ 2) * X ^ 6 + C (2 * c3 * c2) * X ^ 5 + C (c2 ^ 2 + 2 * c3 * c1) * X ^ 4 +
      C (2 * c3 * c0 + 2 * c2 * c1 - 4 * py ^ 2) * X ^ 3 +
      C (c1 ^ 2 + 2 * c2 * c0 - 4 * py ^ 2 * a) * X ^ 2 +
      C (2 * c1 * c0 - 4 * py ^ 2 * b) * X + C (c0 ^ 2 - 4 * py ^ 2 * d)
    have hP6_ne : P6 ≠ 0 := by
      intro h0P
      by_cases hpz : pz = 0
      · by_cases hpx : px = 0
        · have hc := congrArg (fun q : ℝ[X] => q.coeff 3) h0P
          simp only [P6, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
          norm_num at hc
          have hc3 : c3 = 0 := by simp [c3, hpz]
          have hc2 : c2 = 0 := by simp [c2, hpx]
          rw [hc3, hc2] at hc; exact hpy (by nlinarith)
        · have hc := congrArg (fun q : ℝ[X] => q.coeff 4) h0P
          simp only [P6, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
          norm_num at hc
          have hc3 : c3 = 0 := by simp [c3, hpz]
          rw [hc3] at hc; exact hpx (by dsimp only [c2] at hc; nlinarith)
      · have hc := congrArg (fun q : ℝ[X] => q.coeff 6) h0P
        simp only [P6, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
        norm_num at hc; exact hpz (by dsimp only [c3] at hc; nlinarith)
    have hP6_deg : P6.natDegree ≤ 6 := by
      refine natDegree_add_le_of_degree_le ?_ (by rw [natDegree_C]; omega)
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_le _ _) (by simp))
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
      refine natDegree_add_le_of_degree_le ?_ (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
      exact natDegree_add_le_of_degree_le
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
        (le_trans (natDegree_C_mul_X_pow_le _ _) (by norm_num))
    have hT_roots : ∀ x ∈ T, P6.eval x = 0 := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨x0, y0, h0, rfl, _⟩ := hS_aff u hu
      dsimp only
      have hpol := weierstrass_polar_eq a b d p x0 y0 h0 (hS _ hu).1 (hS _ hu).2
      have heq : y0 ^ 2 = x0 ^ 3 + a * x0 ^ 2 + b * x0 + d := by
        have := (WeierstrassCurve.Affine.equation_iff x0 y0).mp h0.1; simp [W] at this; linarith
      have hsq : (c3 * x0 ^ 3 + c2 * x0 ^ 2 + c1 * x0 + c0) ^ 2 =
          4 * py ^ 2 * (x0 ^ 3 + a * x0 ^ 2 + b * x0 + d) := by
        rw [← heq]; dsimp only [c3, c2, c1, c0]; linear_combination (2 * py * y0 +
          ((-pz) * x0 ^ 3 + (3 * px) * x0 ^ 2 + (2 * a * px + b * pz) * x0 + (b * px + 2 * d * pz))) * hpol
      simp only [P6, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hsq
    have hS_inj : Set.InjOn (fun u : W.Point => match u with | .zero => 0 | .some x _ _ => x) S := by
      intro u1 hu1 u2 hu2 heqx
      obtain ⟨x1, y1, h1, rfl, _⟩ := hS_aff u1 hu1
      obtain ⟨x2, y2, h2, rfl, _⟩ := hS_aff u2 hu2
      dsimp only at heqx
      have hp1 := weierstrass_polar_eq a b d p x1 y1 h1 (hS _ hu1).1 (hS _ hu1).2
      have hp2 := weierstrass_polar_eq a b d p x2 y2 h2 (hS _ hu2).1 (hS _ hu2).2
      have hy : y1 = y2 := by
        have h2py : 2 * py ≠ 0 := mul_ne_zero two_ne_zero hpy
        have : 2 * py * (y1 - y2) = 0 := by rw [heqx] at hp1; linarith
        linarith [(mul_eq_zero.mp this).resolve_left h2py]
      subst heqx hy; rfl
    have hcard_eq : T.card = S.card := Finset.card_image_of_injOn hS_inj
    rw [← hcard_eq]
    exact card_finset_roots_le hP6_ne hP6_deg T hT_roots

theorem smooth_weierstrass_group_law (a b d : ℝ)
    (hsmooth : IsSmoothCubic (weierstrassCubic a b d)) :
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    ∃ (φ : W.Point ≃ SmoothCubicPoints (weierstrassCubic a b d)),
      (∀ u v w : W.Point, u ≠ v → u ≠ w → v ≠ w →
        (collinear3 (φ u).1 (φ v).1 (φ w).1 ↔ u + v + w = 0)) ∧
      (∀ (h0 : W.Point) (S : Finset W.Point),
        (∀ h ∈ S, 3 • h + h0 = 0) → S.card ≤ 9) ∧
      (∀ (p : RP2) (S : Finset W.Point),
        (∀ u ∈ S, u ≠ -(2 • u) ∧
          incident p (join (φ u).1 (φ (-(2 • u))).1)) → S.card ≤ 6) := by
  classical
  refine ⟨weierstrassPointEquiv a b d hsmooth, ?_,
    weierstrass_three_torsion_le_nine a b d,
    weierstrass_dual_degree_le_six a b d⟩
  intro u v w huv huw hvw
  exact weierstrass_collinear_iff a b d u v w huv huw hvw

end Conjectures.Goldbach.GreenTao2013
