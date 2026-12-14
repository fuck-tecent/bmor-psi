import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicWeierstrass
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingular

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

lemma card_finset_roots_le {P : ℝ[X]} (hP : P ≠ 0) {d : ℕ} (hdeg : P.natDegree ≤ d)
    (T : Finset ℝ) (hT : ∀ x ∈ T, P.eval x = 0) : T.card ≤ d := by
  have hsub : T ⊆ P.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (IsRoot.def.mpr (hT x hx)))
  calc T.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ d := hdeg

lemma card_affine_fiber_le_two (W : WeierstrassCurve.Affine ℝ) (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (S : Finset W.Point) (T : Finset ℝ)
    (hS : ∀ u ∈ S, ∃ x y h, u = .some x y h ∧ x ∈ T) :
    S.card ≤ 2 * T.card := by
  classical
  have hcard : S.card ≤ ∑ x ∈ T, (S.filter (fun u => ∃ y h, u = .some x y h)).card := by
    calc S.card = (T.biUnion (fun x => S.filter (fun u => ∃ y h, u = .some x y h))).card := by
          congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hu; obtain ⟨x, y, h, rfl, hx⟩ := hS u hu; exact ⟨x, hx, hu, y, h, rfl⟩
          · rintro ⟨_, _, hu, _⟩; exact hu
      _ ≤ ∑ x ∈ T, (S.filter (fun u => ∃ y h, u = .some x y h)).card := Finset.card_biUnion_le
  have hfib : ∀ x ∈ T, (S.filter (fun u => ∃ y h, u = .some x y h)).card ≤ 2 := by
    intro x _
    let F := S.filter (fun u => ∃ y h, u = .some x y h)
    change F.card ≤ 2
    by_cases hne : F.Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      obtain ⟨_, y0, h0, rfl⟩ := Finset.mem_filter.mp hu0
      have hsub : F ⊆ {.some x y0 h0, -(.some x y0 h0)} := by
        intro u hu
        obtain ⟨_, y, h, rfl⟩ := Finset.mem_filter.mp hu
        have heq0 := (WeierstrassCurve.Affine.equation_iff x y0).mp h0.1
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        rw [h1, h3] at heq0 heq
        have hsq : y ^ 2 = y0 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · simp
        · simp only [Finset.mem_insert, Finset.mem_singleton, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.negY, h1, h3]
          right; congr 1; ring
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc S.card ≤ ∑ x ∈ T, (S.filter (fun u => ∃ y h, u = .some x y h)).card := hcard
    _ ≤ ∑ _x ∈ T, 2 := Finset.sum_le_sum hfib
    _ = 2 * T.card := by simp [mul_comm]

lemma weierstrass_nonsingular_of_smooth (a b d : ℝ)
    (hsmooth : IsSmoothCubic (weierstrassCubic a b d)) (x y : ℝ)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + d) :
    ((⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by simp; linarith, ?_⟩
  by_contra h
  push Not at h
  have h1 : 3 * x ^ 2 + 2 * a * x + b = 0 := by have := h.1; simp at this; linarith
  have h2 : y = 0 := by have := h.2; simp at this; linarith
  have hv : (x, y, (1 : ℝ)) ≠ (0, 0, 0) := by intro h0; simp at h0
  apply hsmooth (mkRP2 (x, y, 1) hv)
  rw [isSingularCubic_iff_mkRP2]
  have hfx : (gradCubic (weierstrassCubic a b d) (x, y, 1)).1 = 0 := by
    simp only [gradCubic, weierstrassCubic]; norm_num; linarith
  have hfy : (gradCubic (weierstrassCubic a b d) (x, y, 1)).2.1 = 0 := by
    simp only [gradCubic, weierstrassCubic]; norm_num; linarith
  have hfz : (gradCubic (weierstrassCubic a b d) (x, y, 1)).2.2 = 0 := by
    have heu := euler_cubic (weierstrassCubic a b d) (x, y, 1)
    rw [evalCubic_weierstrass] at heu
    simp only [dot3, hfx, hfy] at heu; linarith
  exact Prod.ext hfx (Prod.ext hfy hfz)

noncomputable def weierstrassToRP2 (a b d : ℝ)
    (u : ((⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine).Point) : RP2 :=
  match u with
  | .zero => mkRP2 (0, 1, 0) unit_y_ne_zero
  | .some x y _ => mkRP2 (x, y, 1) (by intro h; simp at h)

noncomputable def weierstrassPointEquiv (a b d : ℝ)
    (hsmooth : IsSmoothCubic (weierstrassCubic a b d)) :
    ((⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine).Point ≃
      SmoothCubicPoints (weierstrassCubic a b d) := by
  let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
  have hto_mem : ∀ u : W.Point, vanishesCubic (weierstrassCubic a b d) (weierstrassToRP2 a b d u) ∧
      ¬ IsSingularCubic (weierstrassCubic a b d) (weierstrassToRP2 a b d u) := by
    intro u
    refine ⟨?_, hsmooth _⟩
    cases u with
    | zero => change evalCubic (weierstrassCubic a b d) (0, 1, 0) = 0; rw [evalCubic_weierstrass]; ring
    | some x y h =>
      change evalCubic (weierstrassCubic a b d) (x, y, 1) = 0; rw [evalCubic_weierstrass]
      have := (WeierstrassCurve.Affine.equation_iff x y).mp h.1; simp [W] at this; linarith
  let invF : SmoothCubicPoints (weierstrassCubic a b d) → W.Point := fun q =>
    if hz : (repVec q.1).2.2 = 0 then .zero
    else .some ((repVec q.1).1 / (repVec q.1).2.2) ((repVec q.1).2.1 / (repVec q.1).2.2) (by
      apply weierstrass_nonsingular_of_smooth a b d hsmooth
      have hv := (vanishesCubic_iff _ _).mp q.2.1
      rw [evalCubic_weierstrass] at hv
      have hdiv := congrArg (fun t => t / (repVec q.1).2.2 ^ 3) hv
      field_simp at hdiv ⊢; linarith)
  exact
    { toFun := fun u => ⟨weierstrassToRP2 a b d u, hto_mem u⟩
      invFun := invF
      left_inv := fun u => by
        cases u with
        | zero =>
          dsimp only [invF, weierstrassToRP2]
          obtain ⟨c, _, hrep⟩ := (mkRP2_eq_iff unit_y_ne_zero (repVec_ne_zero _)).mp (mkRP2_repVec _).symm
          have hz : (repVec (mkRP2 (0, 1, 0) unit_y_ne_zero)).2.2 = 0 := by
            have := congrArg (fun v => v.2.2) hrep; simp [smul3] at this; exact this
          simp [hz]
        | some x y h =>
          dsimp only [invF, weierstrassToRP2]
          obtain ⟨c, hc, hrep⟩ := (mkRP2_eq_iff (by intro h0; simp at h0) (repVec_ne_zero _)).mp
            (mkRP2_repVec (mkRP2 (x, y, 1) (by intro h0; simp at h0))).symm
          have hz : (repVec (mkRP2 (x, y, 1) (by intro h0; simp at h0))).2.2 = c := by
            have := congrArg (fun v => v.2.2) hrep; simp [smul3] at this; exact this
          have hx : (repVec (mkRP2 (x, y, 1) (by intro h0; simp at h0))).1 = c * x := by
            have := congrArg (fun v => v.1) hrep; simp [smul3] at this; exact this
          have hy : (repVec (mkRP2 (x, y, 1) (by intro h0; simp at h0))).2.1 = c * y := by
            have := congrArg (fun v => v.2.1) hrep; simp [smul3] at this; exact this
          have hzne : (repVec (mkRP2 (x, y, 1) (by intro h0; simp at h0))).2.2 ≠ 0 := by rwa [hz]
          simp only [hzne, ↓reduceDIte, WeierstrassCurve.Affine.Point.some.injEq]
          rw [hx, hy, hz]; exact ⟨mul_div_cancel_left₀ x hc, mul_div_cancel_left₀ y hc⟩
      right_inv := fun q => by
        apply Subtype.ext; dsimp only [invF, weierstrassToRP2]
        by_cases hz : (repVec q.1).2.2 = 0
        · simp only [hz, ↓reduceDIte]
          have hv := (vanishesCubic_iff _ _).mp q.2.1
          rw [evalCubic_weierstrass, hz] at hv
          have hx0 : (repVec q.1).1 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linarith)
          have hy0 : (repVec q.1).2.1 ≠ 0 := by
            intro hy; apply repVec_ne_zero q.1; exact Prod.ext hx0 (Prod.ext hy hz)
          conv_rhs => rw [← mkRP2_repVec q.1]
          rw [mkRP2_eq_iff]
          exact ⟨(repVec q.1).2.1, hy0, Prod.ext (by simp [smul3, hx0]) (Prod.ext (by simp [smul3]) (by simp [smul3, hz]))⟩
        · simp only [hz, ↓reduceDIte]
          conv_rhs => rw [← mkRP2_repVec q.1]
          rw [mkRP2_eq_iff]
          exact ⟨(repVec q.1).2.2, hz, Prod.ext (by simp [smul3]; field_simp)
            (Prod.ext (by simp [smul3]; field_simp) (by simp [smul3]))⟩ }

lemma weierstrass_collinear_iff (a b d : ℝ) :
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    ∀ u v w : W.Point, u ≠ v → u ≠ w → v ≠ w →
      (collinear3 (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d v) (weierstrassToRP2 a b d w) ↔
        u + v + w = 0) := by
  classical
  intro W
  have hzero_case : ∀ v w : W.Point, (0 : W.Point) ≠ v → (0 : W.Point) ≠ w → v ≠ w →
      (collinear3 (weierstrassToRP2 a b d 0) (weierstrassToRP2 a b d v) (weierstrassToRP2 a b d w) ↔
        (0 : W.Point) + v + w = 0) := by
    intro v w hv hw hvw
    cases v with
    | zero => exact (hv rfl).elim
    | some x1 y1 h1 =>
      cases w with
      | zero => exact (hw rfl).elim
      | some x2 y2 h2 =>
        have hcol : collinear3 (weierstrassToRP2 a b d 0) (weierstrassToRP2 a b d (.some x1 y1 h1))
            (weierstrassToRP2 a b d (.some x2 y2 h2)) ↔ x1 = x2 := by
          change collinear3 (mkRP2 (0, 1, 0) _) (mkRP2 (x1, y1, 1) _) (mkRP2 (x2, y2, 1) _) ↔ x1 = x2
          have hne01 : mkRP2 (0, 1, 0) unit_y_ne_zero ≠ mkRP2 (x1, y1, 1) (by intro h; simp at h) := by
            intro h; obtain ⟨c, _, hv⟩ := (mkRP2_eq_iff _ _).mp h
            have := congrArg (fun v => v.2.2) hv; simp [smul3] at this
          rw [collinear3_mkRP2_iff _ _ _ hne01]; simp only [det3, dot3, cross3]
          constructor <;> intro h <;> linarith
        rw [hcol, zero_add, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some]
        have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 ^ 2 + b * x1 + d := by
          have := (WeierstrassCurve.Affine.equation_iff x1 y1).mp h1.1; simp [W] at this; linarith
        have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 ^ 2 + b * x2 + d := by
          have := (WeierstrassCurve.Affine.equation_iff x2 y2).mp h2.1; simp [W] at this; linarith
        have hny : W.negY x2 y2 = -y2 := by simp [W, WeierstrassCurve.Affine.negY]
        constructor
        · intro hx
          have hysq : y1 ^ 2 = y2 ^ 2 := by rw [heq1, heq2, hx]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hy | hy
          · exact (hvw (by subst hx hy; rfl)).elim
          · simp only [WeierstrassCurve.Affine.Point.some.injEq, hny]; exact ⟨hx, hy⟩
        · intro h; simp only [WeierstrassCurve.Affine.Point.some.injEq] at h; exact h.1
  intro u v w huv huw hvw
  by_cases hu : u = 0
  · subst hu; exact hzero_case v w huv huw hvw
  by_cases hv : v = 0
  · subst hv
    have hc : collinear3 (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d 0) (weierstrassToRP2 a b d w) ↔
        collinear3 (weierstrassToRP2 a b d 0) (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d w) := by
      constructor <;> rintro ⟨l, h1, h2, h3⟩ <;> exact ⟨l, h2, h1, h3⟩
    rw [hc, show u + 0 + w = 0 + u + w by abel]
    exact hzero_case u w (Ne.symm huv) hvw huw
  by_cases hw : w = 0
  · subst hw
    have hc : collinear3 (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d v) (weierstrassToRP2 a b d 0) ↔
        collinear3 (weierstrassToRP2 a b d 0) (weierstrassToRP2 a b d u) (weierstrassToRP2 a b d v) := by
      constructor
      · rintro ⟨l, h1, h2, h3⟩; exact ⟨l, h3, h1, h2⟩
      · rintro ⟨l, h1, h2, h3⟩; exact ⟨l, h2, h3, h1⟩
    rw [hc, show u + v + 0 = 0 + u + v by abel]
    exact hzero_case u v (Ne.symm huw) (Ne.symm hvw) huv
  cases u with
  | zero => exact (hu rfl).elim
  | some x1 y1 h1 =>
    cases v with
    | zero => exact (hv rfl).elim
    | some x2 y2 h2 =>
      cases w with
      | zero => exact (hw rfl).elim
      | some x3 y3 h3 =>
        have he1 : y1 ^ 2 = x1 ^ 3 + a * x1 ^ 2 + b * x1 + d := by
          have := (WeierstrassCurve.Affine.equation_iff x1 y1).mp h1.1; simp [W] at this; linarith
        have he2 : y2 ^ 2 = x2 ^ 3 + a * x2 ^ 2 + b * x2 + d := by
          have := (WeierstrassCurve.Affine.equation_iff x2 y2).mp h2.1; simp [W] at this; linarith
        have he3 : y3 ^ 2 = x3 ^ 3 + a * x3 ^ 2 + b * x3 + d := by
          have := (WeierstrassCurve.Affine.equation_iff x3 y3).mp h3.1; simp [W] at this; linarith
        have hcol : collinear3 (weierstrassToRP2 a b d (.some x1 y1 h1))
            (weierstrassToRP2 a b d (.some x2 y2 h2)) (weierstrassToRP2 a b d (.some x3 y3 h3)) ↔
            (x1 - x3) * (y2 - y3) - (x2 - x3) * (y1 - y3) = 0 := by
          change collinear3 (mkRP2 (x1, y1, 1) _) (mkRP2 (x2, y2, 1) _) (mkRP2 (x3, y3, 1) _) ↔ _
          have hne12 : mkRP2 (x1, y1, 1) (by intro h; simp at h) ≠ mkRP2 (x2, y2, 1) (by intro h; simp at h) := by
            intro h; obtain ⟨c, _, hv⟩ := (mkRP2_eq_iff _ _).mp h
            have hc1 : c = 1 := by have := congrArg (fun v => v.2.2) hv; simp [smul3] at this; exact this.symm
            have hx : x1 = x2 := by have := congrArg (fun v => v.1) hv; simp [smul3, hc1] at this; exact this.symm
            have hy : y1 = y2 := by have := congrArg (fun v => v.2.1) hv; simp [smul3, hc1] at this; exact this.symm
            exact huv (by subst hx hy; rfl)
          rw [collinear3_mkRP2_iff _ _ _ hne12]; simp only [det3, dot3, cross3]
          constructor <;> intro h <;> linarith
        rw [hcol]
        constructor
        · intro hdet
          have hx12 : x1 ≠ x2 := by
            intro hxeq
            have hy12 : y2 = -y1 := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he2, he1, hxeq] : y2 ^ 2 = y1 ^ 2) with h | h
              · exact (huv (by subst hxeq h; rfl)).elim
              · exact h
            have hy1 : y1 ≠ 0 := by intro h0; apply huv; subst hxeq; simp [hy12, h0]
            have hx13 : x1 = x3 := by
              have : (x1 - x3) * (-2 * y1) = 0 := by rw [hxeq, hy12] at hdet; rw [hxeq]; linarith
              rcases mul_eq_zero.mp this with h | h
              · linarith
              · exact (hy1 (by linarith)).elim
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he3, he1, ← hx13] : y3 ^ 2 = y1 ^ 2) with h | h
            · exact huw (by subst hx13 h; rfl)
            · exact hvw (by subst hxeq hx13 hy12 h; rfl)
          have hx13 : x1 ≠ x3 := by
            intro hxeq
            have hy13 : y3 = -y1 := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he3, he1, hxeq] : y3 ^ 2 = y1 ^ 2) with h | h
              · exact (huw (by subst hxeq h; rfl)).elim
              · exact h
            have hy1 : y1 ≠ 0 := by intro h0; apply huw; subst hxeq; simp [hy13, h0]
            have : (x2 - x1) * (2 * y1) = 0 := by rw [← hxeq, hy13] at hdet; linarith
            rcases mul_eq_zero.mp this with h | h
            · exact hx12 (by linarith)
            · exact hy1 (by linarith)
          have hx23 : x2 ≠ x3 := by
            intro hxeq
            have hy23 : y3 = -y2 := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he3, he2, hxeq] : y3 ^ 2 = y2 ^ 2) with h | h
              · exact (hvw (by subst hxeq h; rfl)).elim
              · exact h
            have hy2 : y2 ≠ 0 := by intro h0; apply hvw; subst hxeq; simp [hy23, h0]
            have : (x1 - x2) * (2 * y2) = 0 := by rw [← hxeq, hy23] at hdet; linarith
            rcases mul_eq_zero.mp this with h | h
            · exact hx12 (by linarith)
            · exact hy2 (by linarith)
          rw [add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.add_of_X_ne hx12,
            WeierstrassCurve.Affine.Point.neg_some]
          set L := (y1 - y2) / (x1 - x2)
          have hL : W.slope x1 x2 y1 y2 = L := by
            simp only [WeierstrassCurve.Affine.slope, hx12, ↓reduceIte, L]
          have hL_mul : L * (x1 - x2) = y1 - y2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx12)
          have hy3_eq : y3 = y1 + L * (x3 - x1) := by
            have : (x1 - x2) * (y3 - y1 - L * (x3 - x1)) = 0 := by
              linear_combination -hdet - (x3 - x1) * hL_mul
            rcases mul_eq_zero.mp this with h | h
            · exact (hx12 (by linarith)).elim
            · linarith
          have hy2_eq : y2 = y1 + L * (x2 - x1) := by linarith
          have hq2 : x2 ^ 2 + x1 * x2 + x1 ^ 2 + a * (x2 + x1) + b - L ^ 2 * (x2 - x1) - 2 * L * y1 = 0 := by
            have hd2 : (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a * (x2 + x1) + b - L ^ 2 * (x2 - x1) - 2 * L * y1) = 0 := by
              rw [hy2_eq] at he2; linear_combination he1 - he2
            exact (mul_eq_zero.mp hd2).resolve_left (sub_ne_zero.mpr hx12.symm)
          have hq3 : x3 ^ 2 + x1 * x3 + x1 ^ 2 + a * (x3 + x1) + b - L ^ 2 * (x3 - x1) - 2 * L * y1 = 0 := by
            have hd3 : (x3 - x1) * (x3 ^ 2 + x1 * x3 + x1 ^ 2 + a * (x3 + x1) + b - L ^ 2 * (x3 - x1) - 2 * L * y1) = 0 := by
              rw [hy3_eq] at he3; linear_combination he1 - he3
            exact (mul_eq_zero.mp hd3).resolve_left (sub_ne_zero.mpr hx13.symm)
          have hx3_eq : x3 = L ^ 2 - a - x1 - x2 := by
            have hdiff : (x2 - x3) * (x1 + x2 + x3 + a - L ^ 2) = 0 := by linear_combination hq2 - hq3
            linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx23)]
          simp only [WeierstrassCurve.Affine.Point.some.injEq, hL,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, W]
          constructor
          · simp; linarith
          · simp; rw [← hx3_eq, hy3_eq]; ring
        · intro hsum
          have hx12 : x1 ≠ x2 := by
            intro hxeq
            have hy12 : y2 = -y1 := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [he2, he1, hxeq] : y2 ^ 2 = y1 ^ 2) with h | h
              · exact (huv (by subst hxeq h; rfl)).elim
              · exact h
            have hneg : WeierstrassCurve.Affine.Point.some x2 y2 h2 =
                -(WeierstrassCurve.Affine.Point.some x1 y1 h1) := by
              rw [WeierstrassCurve.Affine.Point.neg_some]
              simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, W]
              exact ⟨hxeq.symm, by simp; linarith⟩
            rw [hneg, add_neg_cancel, zero_add] at hsum
            exact hw hsum
          rw [add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.add_of_X_ne hx12,
            WeierstrassCurve.Affine.Point.neg_some] at hsum
          simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.slope,
            hx12, ↓reduceIte, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negY, W] at hsum
          rcases hsum with ⟨hx3, hy3⟩
          simp at hx3 hy3
          have hL3 : y3 = y1 + (y1 - y2) / (x1 - x2) * (x3 - x1) := by rw [hx3] at hy3; linarith
          rw [hL3]; field_simp [sub_ne_zero.mpr hx12]; ring

end Conjectures.Goldbach.GreenTao2013
