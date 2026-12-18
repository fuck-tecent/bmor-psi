import Mathlib

namespace Ms14Gl2Proof

private abbrev stdFintypeGL2 (s : ℕ) [Fact (Nat.Prime s)] :
    Fintype (Matrix.GeneralLinearGroup (Fin 2) (ZMod s)) := inferInstance

section Helpers

variable {s : ℕ} [Fact (Nat.Prime s)]

private abbrev GL2 (s : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)

private lemma prime_two_le : 2 ≤ s := (Fact.out : Nat.Prime s).two_le

private lemma prime_pos : 0 < s := by
  have := prime_two_le (s := s)
  omega

private lemma s_sub_one_pos : 0 < s - 1 := by
  have := prime_two_le (s := s)
  omega

private lemma s_sub_one_ne_zero : s - 1 ≠ 0 := Nat.ne_of_gt (s_sub_one_pos (s := s))

private lemma card_zmod : Fintype.card (ZMod s) = s := ZMod.card s

private lemma card_zmod_units : Fintype.card (ZMod s)ˣ = s - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime s)]

private noncomputable def mkGL (a b c d : ZMod s) (h : a * d - b * c ≠ 0) : GL2 s :=
  Matrix.nonsingInvUnit !![a, b; c, d] (by
    rw [Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr h)

private lemma mkGL_val (a b c d : ZMod s) (h : a * d - b * c ≠ 0) :
    (mkGL a b c d h).val = !![a, b; c, d] := rfl

@[simp]
private lemma mkGL_00 (a b c d : ZMod s) (h : a * d - b * c ≠ 0) :
    (mkGL a b c d h).val 0 0 = a := by
  rw [mkGL_val]; simp

@[simp]
private lemma mkGL_01 (a b c d : ZMod s) (h : a * d - b * c ≠ 0) :
    (mkGL a b c d h).val 0 1 = b := by
  rw [mkGL_val]; simp

@[simp]
private lemma mkGL_10 (a b c d : ZMod s) (h : a * d - b * c ≠ 0) :
    (mkGL a b c d h).val 1 0 = c := by
  rw [mkGL_val]; simp

@[simp]
private lemma mkGL_11 (a b c d : ZMod s) (h : a * d - b * c ≠ 0) :
    (mkGL a b c d h).val 1 1 = d := by
  rw [mkGL_val]; simp

omit [Fact (Nat.Prime s)] in
private lemma gl_ext {g₁ g₂ : GL2 s}
    (h00 : g₁.val 0 0 = g₂.val 0 0) (h01 : g₁.val 0 1 = g₂.val 0 1)
    (h10 : g₁.val 1 0 = g₂.val 1 0) (h11 : g₁.val 1 1 = g₂.val 1 1) : g₁ = g₂ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma gl_det_ne_zero (g : GL2 s) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have h : IsUnit g.val.det := (Matrix.GeneralLinearGroup.det g).isUnit
  rw [Matrix.det_fin_two] at h
  exact h.ne_zero

private lemma gl_mul_val (x y : GL2 s) (i j : Fin 2) :
    (x * y).val i j = x.val i 0 * y.val 0 j + x.val i 1 * y.val 1 j := by
  change (x.val * y.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma borel_diag_ne_zero {g : GL2 s} (hg : g.val 1 0 = 0) :
    g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have h := gl_det_ne_zero g
  rw [hg, mul_zero, sub_zero] at h
  exact mul_ne_zero_iff.mp h

private lemma borel_mul {x y : GL2 s} (hx : x.val 1 0 = 0) (hy : y.val 1 0 = 0) :
    (x * y).val 1 0 = 0 := by
  rw [gl_mul_val, hx, hy, zero_mul, mul_zero, add_zero]

private lemma borel_mul_11 {x y : GL2 s} (hx : x.val 1 0 = 0) :
    (x * y).val 1 1 = x.val 1 1 * y.val 1 1 := by
  rw [gl_mul_val, hx, zero_mul, zero_add]

private lemma borel_inv {x : GL2 s} (hx : x.val 1 0 = 0) : x⁻¹.val 1 0 = 0 := by
  have h10 : (x⁻¹ * x).val 1 0 = 0 := by simp
  rw [gl_mul_val, hx, mul_zero, add_zero] at h10
  have h00 : x.val 0 0 ≠ 0 := (borel_diag_ne_zero hx).1
  exact (mul_eq_zero.mp h10).resolve_right h00

private lemma borel_inv_11 {x : GL2 s} (hx : x.val 1 0 = 0) :
    x⁻¹.val 1 1 = (x.val 1 1)⁻¹ := by
  have h11 : (x⁻¹ * x).val 1 1 = 1 := by simp
  rw [borel_mul_11 (borel_inv hx)] at h11
  exact eq_inv_of_mul_eq_one_left h11

private lemma borel_conj_mem_iff {b g : GL2 s} (hb : b.val 1 0 = 0) :
    (b⁻¹ * g * b).val 1 0 = 0 ↔ g.val 1 0 = 0 := by
  constructor
  · intro h
    have heq : g = b * (b⁻¹ * g * b) * b⁻¹ := by group
    rw [heq]
    exact borel_mul (borel_mul hb h) (borel_inv hb)
  · intro hg
    exact borel_mul (borel_mul (borel_inv hb) hg) hb

private lemma borel_conj_11 {b g : GL2 s} (hb : b.val 1 0 = 0) (hg : g.val 1 0 = 0) :
    (b⁻¹ * g * b).val 1 1 = g.val 1 1 := by
  rw [borel_mul_11 (borel_mul (borel_inv hb) hg), borel_mul_11 (borel_inv hb),
    borel_inv_11 hb]
  have hd : b.val 1 1 ≠ 0 := (borel_diag_ne_zero hb).2
  field_simp [hd]

-- Weyl element w = [[0, 1], [1, 0]]
private noncomputable def wMat (s : ℕ) [Fact (Nat.Prime s)] : GL2 s :=
  mkGL 0 1 1 0 (by simp)

@[simp] private lemma wMat_00 : (wMat s).val 0 0 = 0 := by simp [wMat]
@[simp] private lemma wMat_01 : (wMat s).val 0 1 = 1 := by simp [wMat]
@[simp] private lemma wMat_10 : (wMat s).val 1 0 = 1 := by simp [wMat]
@[simp] private lemma wMat_11 : (wMat s).val 1 1 = 0 := by simp [wMat]

private lemma wMat_mul_wMat : wMat s * wMat s = 1 := by
  apply gl_ext <;> simp [gl_mul_val]

private lemma wMat_inv : (wMat s)⁻¹ = wMat s :=
  inv_eq_of_mul_eq_one_left (wMat_mul_wMat (s := s))

private lemma wMat_conj_val (h : GL2 s) :
    ((wMat s)⁻¹ * h * wMat s).val 0 0 = h.val 1 1 ∧
    ((wMat s)⁻¹ * h * wMat s).val 0 1 = h.val 1 0 ∧
    ((wMat s)⁻¹ * h * wMat s).val 1 0 = h.val 0 1 ∧
    ((wMat s)⁻¹ * h * wMat s).val 1 1 = h.val 0 0 := by
  rw [wMat_inv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gl_mul_val]

-- Explicit Bruhat decomposition for t ∉ B
private lemma bruhat_decomp {t : GL2 s} (ht : t.val 1 0 ≠ 0) :
    ∃ b₁ b₂ : GL2 s, b₁.val 1 0 = 0 ∧ b₂.val 1 0 = 0 ∧ t = b₁ * wMat s * b₂ := by
  set p := t.val 0 0 with hp
  set q := t.val 0 1 with hq
  set r := t.val 1 0 with hr_def
  set u := t.val 1 1 with hu
  have hr : r ≠ 0 := ht
  have hdet : p * u - q * r ≠ 0 := gl_det_ne_zero t
  have hb2_det : r * (q - p * r⁻¹ * u) - u * 0 ≠ 0 := by
    have h1 : r * (q - p * r⁻¹ * u) - u * 0 = -(p * u - q * r) := by
      field_simp [hr]
      ring
    rw [h1]
    exact neg_ne_zero.mpr hdet
  refine ⟨mkGL 1 (p * r⁻¹) 0 1 (by simp), mkGL r u 0 (q - p * r⁻¹ * u) hb2_det, ?_, ?_, ?_⟩
  · simp
  · simp
  · apply gl_ext
    · simp only [gl_mul_val, mkGL_00, mkGL_01, mkGL_10, wMat_00, wMat_01, wMat_10, wMat_11,
        mul_zero, mul_one, zero_add, add_zero]
      rw [← hp]
      exact (inv_mul_cancel_right₀ hr p).symm
    · simp only [gl_mul_val, mkGL_00, mkGL_01, mkGL_11, wMat_00, wMat_01, wMat_10, wMat_11,
        mul_zero, one_mul, mul_one, zero_add, add_zero]
      rw [← hq]
      ring
    · simp only [gl_mul_val, mkGL_00, mkGL_10, mkGL_11, wMat_00, wMat_01, wMat_10, wMat_11,
        mul_zero, one_mul, mul_one, zero_add, add_zero]
      exact hr_def
    · simp only [gl_mul_val, mkGL_01, mkGL_10, mkGL_11, wMat_00, wMat_01, wMat_10, wMat_11,
        mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
      exact hu

-- Cardinality lemmas
private lemma card_B (B : Finset (GL2 s)) (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0) :
    B.card = s * (s - 1) ^ 2 := by
  have hbij : B.card = (Finset.univ : Finset ((ZMod s)ˣ × ZMod s × (ZMod s)ˣ)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkGL x.1.val x.2.1 0 x.2.2.val (by
        simp [mul_ne_zero x.1.ne_zero x.2.2.ne_zero]))
      (fun x _ => by rw [hB]; simp)
      (fun x₁ _ x₂ _ h => by
        have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
        rw [mkGL_00, mkGL_00] at h00
        have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
        rw [mkGL_01, mkGL_01] at h01
        have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
        rw [mkGL_11, mkGL_11] at h11
        exact Prod.ext (Units.ext h00) (Prod.ext h01 (Units.ext h11)))
      (fun g hg => by
        have h10 : g.val 1 0 = 0 := (hB g).mp hg
        obtain ⟨h00, h11⟩ := borel_diag_ne_zero h10
        refine ⟨(Units.mk0 (g.val 0 0) h00, g.val 0 1, Units.mk0 (g.val 1 1) h11),
          Finset.mem_univ _, ?_⟩
        apply gl_ext <;> simp [h10])
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_zmod_units, card_zmod]
  ring

private lemma card_N0 (N₀ : Finset (GL2 s))
    (hN : ∀ g, g ∈ N₀ ↔ g.val 1 0 = 0 ∧ g.val 1 1 = 1) :
    N₀.card = s * (s - 1) := by
  have hbij : N₀.card = (Finset.univ : Finset ((ZMod s)ˣ × ZMod s)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkGL x.1.val x.2 0 1 (by simp [x.1.ne_zero]))
      (fun x _ => by rw [hN]; simp)
      (fun x₁ _ x₂ _ h => by
        have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
        rw [mkGL_00, mkGL_00] at h00
        have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
        rw [mkGL_01, mkGL_01] at h01
        exact Prod.ext (Units.ext h00) h01)
      (fun g hg => by
        obtain ⟨h10, h11⟩ := (hN g).mp hg
        have h00 : g.val 0 0 ≠ 0 := (borel_diag_ne_zero h10).1
        refine ⟨(Units.mk0 (g.val 0 0) h00, g.val 0 1), Finset.mem_univ _, ?_⟩
        apply gl_ext <;> simp [h10, h11])
  rw [hbij, Finset.card_univ, Fintype.card_prod, card_zmod_units, card_zmod]
  ring

private lemma card_B_compl (B : Finset (GL2 s)) (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0) :
    Bᶜ.card = s ^ 2 * (s - 1) ^ 2 := by
  have hbij : Bᶜ.card =
      (Finset.univ : Finset (ZMod s × ZMod s × (ZMod s)ˣ × (ZMod s)ˣ)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkGL x.1 ((x.1 * x.2.1 - x.2.2.2.val) * x.2.2.1.val⁻¹) x.2.2.1.val x.2.1 (by
        have hc : x.2.2.1.val ≠ 0 := x.2.2.1.ne_zero
        have heq : x.1 * x.2.1 - (x.1 * x.2.1 - x.2.2.2.val) * x.2.2.1.val⁻¹ * x.2.2.1.val =
            x.2.2.2.val := by
          field_simp [hc]
          ring
        rw [heq]
        exact x.2.2.2.ne_zero))
      (fun x _ => by
        rw [Finset.mem_compl, hB, mkGL_10]
        exact x.2.2.1.ne_zero)
      (fun x₁ _ x₂ _ h => by
        have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
        rw [mkGL_00, mkGL_00] at h00
        have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
        rw [mkGL_01, mkGL_01] at h01
        have h10 := congrArg (fun g : GL2 s => g.val 1 0) h
        rw [mkGL_10, mkGL_10] at h10
        have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
        rw [mkGL_11, mkGL_11] at h11
        have hΔ : x₁.2.2.2.val = x₂.2.2.2.val := by
          have := congrArg (fun v => v * x₁.2.2.1.val) h01
          rw [h00, h11, h10] at this
          have hc2 : x₂.2.2.1.val ≠ 0 := x₂.2.2.1.ne_zero
          field_simp [hc2] at this
          linear_combination -this
        exact Prod.ext h00 (Prod.ext h11 (Prod.ext (Units.ext h10) (Units.ext hΔ))))
      (fun g hg => by
        rw [Finset.mem_compl, hB] at hg
        have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := gl_det_ne_zero g
        refine ⟨(g.val 0 0, g.val 1 1, Units.mk0 (g.val 1 0) hg,
          Units.mk0 (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) hdet),
          Finset.mem_univ _, ?_⟩
        apply gl_ext
        · simp
        · simp only [mkGL_01, Units.val_mk0]
          field_simp [hg]
          ring
        · simp
        · simp)
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    card_zmod, card_zmod_units]
  ring

private lemma card_GL2 (B : Finset (GL2 s)) (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0) :
    Fintype.card (GL2 s) = s * (s - 1) * (s ^ 2 - 1) := by
  have hsplit : Fintype.card (GL2 s) = B.card + Bᶜ.card :=
    (Finset.card_add_card_compl B).symm
  rw [hsplit, card_B B hB, card_B_compl B hB]
  have hs : 2 ≤ s := prime_two_le
  have h1 : 1 ≤ s := by omega
  have h2 : 1 ≤ s ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private lemma card_rank_one_defect
    [DecidablePred (fun g : GL2 s => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)] :
    (Finset.univ.filter (fun g : GL2 s => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)).card =
      s ^ 3 - 2 * s - 1 := by
  classical
  let D : Finset (GL2 s) :=
    Finset.univ.filter (fun g : GL2 s => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)
  have hD_eq : (Finset.univ.filter (fun g : GL2 s => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)).card =
      D.card :=
    congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [hD_eq]
  let D_B := D.filter (fun g => g.val 1 0 = 0)
  let D_out := D.filter (fun g => ¬ g.val 1 0 = 0)
  have hdisj : Disjoint D_B D_out := by
    rw [Finset.disjoint_left]
    intro g hgB hgOut
    exact (Finset.mem_filter.mp hgOut).2 (Finset.mem_filter.mp hgB).2
  have hunion : D = D_B ∪ D_out := by
    ext g
    simp only [D_B, D_out, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : D.card = D_B.card + D_out.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Step 1: Count D_out = s * (s - 1)^2
  have hD_out : D_out.card = s * (s - 1) ^ 2 := by
    have hbij : D_out.card = (Finset.univ : Finset (ZMod s × (ZMod s)ˣ × (ZMod s)ˣ)).card := by
      symm
      refine Finset.card_bij
        (fun x _ => mkGL x.1 ((x.1 - 1) * (x.2.2.val - x.1) * x.2.1.val⁻¹)
          x.2.1.val (x.2.2.val + 1 - x.1) (by
            have hc : x.2.1.val ≠ 0 := x.2.1.ne_zero
            have heq : x.1 * (x.2.2.val + 1 - x.1) -
                (x.1 - 1) * (x.2.2.val - x.1) * x.2.1.val⁻¹ * x.2.1.val = x.2.2.val := by
              field_simp [hc]
              ring
            rw [heq]
            exact x.2.2.ne_zero))
        (fun x _ => by
          simp only [D_out, D, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro h1
            have h10 := congrArg (fun g : GL2 s => g.val 1 0) h1
            rw [mkGL_10] at h10
            have h1_10 : ((1 : GL2 s).val 1 0) = 0 := by simp
            rw [h1_10] at h10
            exact x.2.1.ne_zero h10
          · rw [Matrix.det_fin_two]
            simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
              zero_ne_one, not_false_eq_true, one_ne_zero, sub_zero,
              mkGL_00, mkGL_01, mkGL_10, mkGL_11]
            have hc : x.2.1.val ≠ 0 := x.2.1.ne_zero
            field_simp [hc]
            ring
          · rw [mkGL_10]
            exact x.2.1.ne_zero)
        (fun x₁ _ x₂ _ h => by
          have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
          rw [mkGL_00, mkGL_00] at h00
          have h10 := congrArg (fun g : GL2 s => g.val 1 0) h
          rw [mkGL_10, mkGL_10] at h10
          have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
          rw [mkGL_11, mkGL_11] at h11
          have hΔ : x₁.2.2.val = x₂.2.2.val := by
            rw [h00] at h11
            linear_combination h11
          exact Prod.ext h00 (Prod.ext (Units.ext h10) (Units.ext hΔ)))
        (fun g hg => by
          simp only [D_out, D, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          obtain ⟨⟨_, hdet1⟩, hc⟩ := hg
          rw [Matrix.det_fin_two] at hdet1
          simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
            zero_ne_one, not_false_eq_true, one_ne_zero, sub_zero] at hdet1
          have hΔ : g.val 0 0 + g.val 1 1 - 1 ≠ 0 := by
            have hdetg := gl_det_ne_zero g
            have heq : g.val 0 0 + g.val 1 1 - 1 =
                g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 -
                ((g.val 0 0 - 1) * (g.val 1 1 - 1) - g.val 0 1 * g.val 1 0) := by ring
            rw [heq, hdet1, sub_zero]
            exact hdetg
          refine ⟨(g.val 0 0, Units.mk0 (g.val 1 0) hc,
            Units.mk0 (g.val 0 0 + g.val 1 1 - 1) hΔ), Finset.mem_univ _, ?_⟩
          apply gl_ext
          · simp
          · simp only [mkGL_01, Units.val_mk0]
            field_simp [hc]
            linear_combination hdet1
          · simp
          · simp only [mkGL_11, Units.val_mk0]
            ring)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_zmod, card_zmod_units]
    ring
  -- Step 2: Count D_B = 2 * s * (s - 1) - s - 1
  let A1 : Finset (GL2 s) := Finset.univ.filter (fun g => g.val 1 0 = 0 ∧ g.val 0 0 = 1)
  let A2 : Finset (GL2 s) := Finset.univ.filter (fun g => g.val 1 0 = 0 ∧ g.val 1 1 = 1)
  have hDB_eq : D_B = (A1 ∪ A2).erase 1 := by
    ext g
    simp only [D_B, D, A1, A2, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, hdet1⟩, h10⟩
      refine ⟨hne, ?_⟩
      rw [Matrix.det_fin_two] at hdet1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero, sub_zero, h10, mul_zero, sub_zero] at hdet1
      rcases mul_eq_zero.mp hdet1 with h00 | h11
      · exact Or.inl ⟨h10, sub_eq_zero.mp h00⟩
      · exact Or.inr ⟨h10, sub_eq_zero.mp h11⟩
    · rintro ⟨hne, (⟨h10, h00⟩ | ⟨h10, h11⟩)⟩
      · refine ⟨⟨hne, ?_⟩, h10⟩
        rw [Matrix.det_fin_two]
        simp [h10, h00]
      · refine ⟨⟨hne, ?_⟩, h10⟩
        rw [Matrix.det_fin_two]
        simp [h10, h11]
  have h1_mem : (1 : GL2 s) ∈ A1 ∪ A2 := by
    simp [A1]
  have hA1_card : A1.card = s * (s - 1) := by
    have hbij : A1.card = (Finset.univ : Finset (ZMod s × (ZMod s)ˣ)).card := by
      symm
      refine Finset.card_bij
        (fun x _ => mkGL 1 x.1 0 x.2.val (by simp [x.2.ne_zero]))
        (fun x _ => by simp [A1])
        (fun x₁ _ x₂ _ h => by
          have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
          rw [mkGL_01, mkGL_01] at h01
          have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
          rw [mkGL_11, mkGL_11] at h11
          exact Prod.ext h01 (Units.ext h11))
        (fun g hg => by
          simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have h11 : g.val 1 1 ≠ 0 := (borel_diag_ne_zero hg.1).2
          refine ⟨(g.val 0 1, Units.mk0 (g.val 1 1) h11), Finset.mem_univ _, ?_⟩
          apply gl_ext <;> simp [hg.1, hg.2])
    rw [hbij, Finset.card_univ, Fintype.card_prod, card_zmod, card_zmod_units]
  have hA2_card : A2.card = s * (s - 1) :=
    card_N0 A2 (fun g => by simp [A2])
  have hInter_card : (A1 ∩ A2).card = s := by
    have hbij : (A1 ∩ A2).card = (Finset.univ : Finset (ZMod s)).card := by
      symm
      refine Finset.card_bij
        (fun b _ => mkGL 1 b 0 1 (by simp))
        (fun b _ => by simp [A1, A2])
        (fun b₁ _ b₂ _ h => by
          have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
          rw [mkGL_01, mkGL_01] at h01
          exact h01)
        (fun g hg => by
          simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨g.val 0 1, Finset.mem_univ _, ?_⟩
          apply gl_ext <;> simp [hg.1.1, hg.1.2, hg.2.2])
    rw [hbij, Finset.card_univ, card_zmod]
  have hUnion_card : (A1 ∪ A2).card + s = 2 * (s * (s - 1)) := by
    have h := Finset.card_union_add_card_inter A1 A2
    rw [hA1_card, hA2_card, hInter_card] at h
    omega
  have hDB_card : D_B.card + 1 = (A1 ∪ A2).card := by
    rw [hDB_eq, Finset.card_erase_add_one h1_mem]
  rw [hsplit, hD_out]
  have hs : 2 ≤ s := prime_two_le
  have h1 : 1 ≤ s := by omega
  have hsq : 4 ≤ s * s := by nlinarith
  have hcube : s ^ 3 = s * s * s := by ring
  have h2 : 2 * s ≤ s ^ 3 := by nlinarith
  have h3 : 1 ≤ s ^ 3 - 2 * s := by
    have h21 : 2 * s + 1 ≤ s ^ 3 := by nlinarith
    omega
  zify [h1, h2, h3] at hUnion_card hDB_card ⊢
  linarith

-- Character theory on (ZMod s)ˣ
private lemma char_norm_eq_one (ξ : (ZMod s)ˣ →* ℂ) (u : (ZMod s)ˣ) : ‖ξ u‖ = 1 := by
  have hn : Fintype.card (ZMod s)ˣ ≠ 0 := by
    rw [card_zmod_units]
    exact s_sub_one_ne_zero
  have hpow : (ξ u) ^ Fintype.card (ZMod s)ˣ = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hnorm : ‖ξ u‖ ^ Fintype.card (ZMod s)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp hnorm

private lemma char_conj_eq_inv (ξ : (ZMod s)ˣ →* ℂ) (u : (ZMod s)ˣ) :
    starRingEnd ℂ (ξ u) = ξ u⁻¹ := by
  have h1 : ξ u * starRingEnd ℂ (ξ u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, char_norm_eq_one ξ u]
    simp
  have h2 : ξ u * ξ u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hne : ξ u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_char_eq (ξ : (ZMod s)ˣ →* ℂ) [Decidable (ξ = 1)] :
    (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u) =
      if ξ = 1 then ((s - 1 : ℕ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [MonoidHom.one_apply, Finset.sum_const, Finset.card_univ, card_zmod_units,
      nsmul_eq_mul, mul_one]
  · have hex : ∃ v : (ZMod s)ˣ, ξ v ≠ 1 := by
      by_contra hall
      push Not at hall
      apply h
      ext u
      exact hall u
    obtain ⟨v, hv⟩ := hex
    have hmul : ξ v * (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u) =
        (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun u => ?_)
      simp [map_mul]
    have hsub : (ξ v - 1) * (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hv)

private lemma sum_char_mul_conj (ξ ξ' : (ZMod s)ˣ →* ℂ) [Decidable (ξ = ξ')] :
    (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u * starRingEnd ℂ (ξ' u)) =
      if ξ = ξ' then ((s - 1 : ℕ) : ℂ) else 0 := by
  let η : (ZMod s)ˣ →* ℂ :=
    { toFun := fun u => ξ u * ξ' u⁻¹
      map_one' := by simp
      map_mul' := fun u v => by
        rw [mul_inv, map_mul, map_mul]
        ring }
  have hη_eq : η = 1 ↔ ξ = ξ' := by
    constructor
    · intro h
      ext u
      have hu : ξ u * ξ' u⁻¹ = 1 := DFunLike.congr_fun h u
      have hmul : ξ' u * ξ' u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have hne : ξ' u⁻¹ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact zero_ne_one hmul
      exact mul_right_cancel₀ hne (hu.trans hmul.symm)
    · intro h
      subst h
      ext u
      change ξ u * ξ u⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
  have hsum : (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => ξ u * starRingEnd ℂ (ξ' u)) =
      (Finset.univ : Finset (ZMod s)ˣ).sum (fun u => η u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [char_conj_eq_inv]
    rfl
  rw [hsum]
  classical
  rw [sum_char_eq η]
  by_cases h : ξ = ξ'
  · simp [h, hη_eq.mpr h]
  · simp [h, mt hη_eq.mp h]

-- Construction of the finite set χs of all s - 1 characters of (ZMod s)ˣ
private lemma exists_all_chars :
    ∃ χs : Finset ((ZMod s)ˣ →* ℂ),
      χs.card = s - 1 ∧
      (∀ ξ : (ZMod s)ˣ →* ℂ, ξ ∈ χs) ∧
      (∀ u : (ZMod s)ˣ, χs.sum (fun ξ => ξ u) = if u = 1 then ((s - 1 : ℕ) : ℂ) else 0) := by
  classical
  set n : ℕ := s - 1 with hn_def
  have hn_pos : 0 < n := s_sub_one_pos (s := s)
  have hn_ne : n ≠ 0 := s_sub_one_ne_zero (s := s)
  have : NeZero n := ⟨hn_ne⟩
  have hcard : Fintype.card (ZMod s)ˣ = n := card_zmod_units
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod s)ˣ)
  have hord : orderOf g₀ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card, hcard]
  have hpow_g₀ : g₀ ^ n = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  let φ_fun : ZMod n → (ZMod s)ˣ := fun k => g₀ ^ k.val
  have hφ_mul : ∀ a b : ZMod n, φ_fun (a + b) = φ_fun a * φ_fun b := by
    intro a b
    dsimp only [φ_fun]
    rw [← pow_add, ZMod.val_add]
    have hmod : (a.val + b.val) = n * ((a.val + b.val) / n) + (a.val + b.val) % n :=
      (Nat.div_add_mod (a.val + b.val) n).symm
    conv_rhs => rw [hmod, pow_add, pow_mul, hpow_g₀, one_pow, one_mul]
  have hφ_inj : Function.Injective φ_fun := by
    intro a b hab
    dsimp only [φ_fun] at hab
    have hlt_a : a.val < orderOf g₀ := by rw [hord]; exact a.val_lt
    have hlt_b : b.val < orderOf g₀ := by rw [hord]; exact b.val_lt
    have hval : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : g₀ ^ (b.val - a.val) = 1 := by
          have : g₀ ^ a.val * g₀ ^ (b.val - a.val) = g₀ ^ a.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hab]
          exact mul_left_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        have hpos : 0 < b.val - a.val := Nat.sub_pos_of_lt hlt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hsub : g₀ ^ (a.val - b.val) = 1 := by
          have : g₀ ^ b.val * g₀ ^ (a.val - b.val) = g₀ ^ b.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hab]
          exact mul_left_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hsub
        have hpos : 0 < a.val - b.val := Nat.sub_pos_of_lt hgt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    exact (ZMod.val_injective n) hval
  have hφ_bij : Function.Bijective φ_fun := by
    refine (Fintype.bijective_iff_injective_and_card φ_fun).mpr ⟨hφ_inj, ?_⟩
    rw [ZMod.card, hcard]
  let e : ZMod n ≃ (ZMod s)ˣ := Equiv.ofBijective φ_fun hφ_bij
  have he_symm_mul : ∀ u v : (ZMod s)ˣ, e.symm (u * v) = e.symm u + e.symm v := by
    intro u v
    apply e.injective
    rw [Equiv.apply_symm_apply]
    have h1 : e (e.symm u + e.symm v) = φ_fun (e.symm u + e.symm v) := rfl
    rw [h1, hφ_mul]
    change u * v = e (e.symm u) * e (e.symm v)
    simp
  have he_symm_one : e.symm 1 = 0 := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change (1 : (ZMod s)ˣ) = g₀ ^ (0 : ZMod n).val
    simp
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  have hζ_pow_n : ζ ^ n = 1 := hζ.pow_eq_one
  let charOf : Fin n → ((ZMod s)ˣ →* ℂ) := fun j =>
    { toFun := fun u => (ζ ^ j.val) ^ (e.symm u).val
      map_one' := by rw [he_symm_one]; simp
      map_mul' := fun u v => by
        rw [he_symm_mul, ← pow_add, ZMod.val_add]
        have hpow_j : (ζ ^ j.val) ^ n = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ_pow_n, one_pow]
        have hmod : ((e.symm u).val + (e.symm v).val) =
            n * (((e.symm u).val + (e.symm v).val) / n) +
            ((e.symm u).val + (e.symm v).val) % n :=
          (Nat.div_add_mod _ n).symm
        conv_rhs => rw [hmod, pow_add, pow_mul, hpow_j, one_pow, one_mul] }
  have hcharOf_g0 : ∀ j : Fin n, charOf j g₀ = ζ ^ j.val := by
    intro j
    change (ζ ^ j.val) ^ (e.symm g₀).val = ζ ^ j.val
    by_cases hn1 : n = 1
    · have hj0 : j.val = 0 := by omega
      simp [hj0]
    · have he1 : e (1 : ZMod n) = g₀ := by
        change g₀ ^ (1 : ZMod n).val = g₀
        rw [ZMod.val_one'' hn1, pow_one]
      have hsymm : e.symm g₀ = 1 := by
        rw [← he1, Equiv.symm_apply_apply]
      rw [hsymm, ZMod.val_one'' hn1, pow_one]
  have hpow_inj : ∀ j₁ j₂ : Fin n, ζ ^ j₁.val = ζ ^ j₂.val → j₁ = j₂ := by
    intro j₁ j₂ hij
    exact Fin.ext (hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j₂.isLt)) hij)
  have hcharOf_inj : Function.Injective charOf := by
    intro j₁ j₂ h
    have hg := DFunLike.congr_fun h g₀
    rw [hcharOf_g0, hcharOf_g0] at hg
    exact hpow_inj j₁ j₂ hg
  let χs : Finset ((ZMod s)ˣ →* ℂ) := Finset.univ.image charOf
  refine ⟨χs, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hcharOf_inj, Finset.card_univ, Fintype.card_fin]
  · intro ξ
    have hw_pow : (ξ g₀) ^ n = 1 := by
      rw [← map_pow, hpow_g₀, map_one]
    have hw_mem : ξ g₀ ∈ (Finset.univ : Finset (Fin n)).image (fun j => ζ ^ j.val) := by
      let S : Finset ℂ := (Finset.univ : Finset (Fin n)).image (fun j => ζ ^ j.val)
      have hS_card : S.card = n := by
        rw [Finset.card_image_of_injective _ hpow_inj]
        simp
      let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C 1
      have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
      have hP_ne : P ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hP_deg
        exact hn_ne hP_deg.symm
      have hS_sub : S ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hζ_pow_n, one_pow, sub_self]
      have hcard_le : P.roots.toFinset.card ≤ n := by
        calc P.roots.toFinset.card
            ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = n := hP_deg
      have hS_eq : S = P.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hS_sub (by omega)
      change ξ g₀ ∈ S
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hw_pow]
    rcases Finset.mem_image.mp hw_mem with ⟨j, _, hj⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    ext u
    have hu : u = g₀ ^ (e.symm u).val := (e.apply_symm_apply u).symm
    conv_rhs => rw [hu]
    rw [map_pow, ← hj]
    rfl
  · intro u
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => hcharOf_inj h)]
    have hsum_eq : (Finset.univ : Finset (Fin n)).sum (fun j => charOf j u) =
        (Finset.range n).sum (fun j => (ζ ^ (e.symm u).val) ^ j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      change (ζ ^ j.val) ^ (e.symm u).val = (ζ ^ (e.symm u).val) ^ j.val
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsum_eq]
    split_ifs with hu
    · subst hu
      rw [he_symm_one]
      simp
    · set r : ℂ := ζ ^ (e.symm u).val
      have hr_ne : r ≠ 1 := by
        have hne0 : (e.symm u).val ≠ 0 := by
          intro h0
          apply hu
          have hsymm0 : e.symm u = 0 := (ZMod.val_eq_zero _).mp h0
          rw [← he_symm_one] at hsymm0
          exact e.symm.injective hsymm0
        exact hζ.pow_ne_one_of_pos_of_lt hne0 (e.symm u).val_lt
      have hr_pow : r ^ n = 1 := by
        dsimp only [r]
        rw [← pow_mul, mul_comm, pow_mul, hζ_pow_n, one_pow]
      have hgeom := geom_sum_mul r n
      rw [hr_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

-- Value at identity: ψ ξ 1 = s + 1
private lemma psi_one_eq
    (B : Finset (GL2 s)) (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0)
    (xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ)
    (hxiExt : ∀ ξ a, xiExt ξ a = if h : a = 0 then 0 else ξ (Units.mk0 a h))
    (ψ : ((ZMod s)ˣ →* ℂ) → GL2 s → ℂ)
    [DecidablePred (fun x : GL2 s => x⁻¹ * (1 : GL2 s) * x ∈ B)]
    (hψ : ∀ ξ, ψ ξ 1 = ((B.card : ℂ)⁻¹) *
      (Finset.univ.filter (fun x : GL2 s => x⁻¹ * (1 : GL2 s) * x ∈ B)).sum
        (fun x => xiExt ξ ((x⁻¹ * (1 : GL2 s) * x).val 1 1)))
    (ξ : (ZMod s)ˣ →* ℂ) :
    ψ ξ 1 = ((s + 1 : ℕ) : ℂ) := by
  have hcardG : Fintype.card (GL2 s) = s * (s - 1) * (s ^ 2 - 1) := card_GL2 B hB
  have hcardB : B.card = s * (s - 1) ^ 2 := card_B B hB
  have hfilt : Finset.univ.filter (fun x : GL2 s => x⁻¹ * (1 : GL2 s) * x ∈ B) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hB]
    have hx1 : x⁻¹ * (1 : GL2 s) * x = 1 := by group
    rw [hx1]
    simp
  rw [hψ, hfilt]
  have hterm : ∀ x : GL2 s, xiExt ξ ((x⁻¹ * (1 : GL2 s) * x).val 1 1) = 1 := by
    intro x
    have hx1 : x⁻¹ * (1 : GL2 s) * x = 1 := by group
    rw [hx1, hxiExt]
    have h10 : ((1 : GL2 s).val 1 1) ≠ 0 := by simp
    rw [dite_eq_right h10]
    have hu : Units.mk0 ((1 : GL2 s).val 1 1) h10 = 1 := by
      apply Units.ext
      simp
    rw [hu, map_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hs2 : 2 ≤ s := prime_two_le
  have hB_pos : 0 < B.card := by
    rw [hcardB]
    exact Nat.mul_pos prime_pos (pow_pos s_sub_one_pos 2)
  have hB_ne : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
  have hratio : (Fintype.card (GL2 s) : ℂ) = (B.card : ℂ) * ((s + 1 : ℕ) : ℂ) := by
    rw [hcardG, hcardB]
    have h1 : 1 ≤ s := by omega
    have h2 : 1 ≤ s ^ 2 := by nlinarith
    have hnat : s * (s - 1) * (s ^ 2 - 1) = s * (s - 1) ^ 2 * (s + 1) := by
      zify [h1, h2]
      ring
    exact_mod_cast hnat
  rw [hratio]
  field_simp [hB_ne]

-- Bruhat-Mackey inner product formula
private lemma bruhat_mackey_inner
    (B : Finset (GL2 s)) (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0)
    (xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ)
    (hxiExt : ∀ ξ a, xiExt ξ a = if h : a = 0 then 0 else ξ (Units.mk0 a h))
    (ψ : ((ZMod s)ˣ →* ℂ) → GL2 s → ℂ)
    [∀ g : GL2 s, DecidablePred (fun x : GL2 s => x⁻¹ * g * x ∈ B)]
    (hψ : ∀ ξ g, ψ ξ g = ((B.card : ℂ)⁻¹) *
      (Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ B)).sum
        (fun x => xiExt ξ ((x⁻¹ * g * x).val 1 1)))
    (ξ ξ' : (ZMod s)ˣ →* ℂ)
    [Decidable (ξ = ξ')] [Decidable (ξ = 1 ∧ ξ' = 1)] :
    ((Fintype.card (GL2 s) : ℂ)⁻¹) *
      Finset.univ.sum (fun g : GL2 s => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
    (if ξ = ξ' then (1 : ℂ) else 0) + (if ξ = 1 ∧ ξ' = 1 then (1 : ℂ) else 0) := by
  classical
  let f : ((ZMod s)ˣ →* ℂ) → GL2 s → ℂ := fun η h =>
    if h ∈ B then xiExt η (h.val 1 1) else 0
  have hψ_eq : ∀ η g, ψ η g = ((B.card : ℂ)⁻¹) *
      Finset.univ.sum (fun x : GL2 s => f η (x⁻¹ * g * x)) := by
    intro η g
    rw [hψ]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [f]
    by_cases hx : x⁻¹ * g * x ∈ B <;> simp [hx]
  have hf_conj : ∀ (η : (ZMod s)ˣ →* ℂ) (b h : GL2 s), b ∈ B → f η (b⁻¹ * h * b) = f η h := by
    intro η b h hb
    have hb10 : b.val 1 0 = 0 := (hB b).mp hb
    dsimp only [f]
    by_cases hh : h ∈ B
    · have hh10 : h.val 1 0 = 0 := (hB h).mp hh
      have hconj_mem : b⁻¹ * h * b ∈ B := (hB _).mpr ((borel_conj_mem_iff hb10).mpr hh10)
      simp [hconj_mem, hh, borel_conj_11 hb10 hh10]
    · have hh10 : h.val 1 0 ≠ 0 := fun h0 => hh ((hB h).mpr h0)
      have hconj_nmem : b⁻¹ * h * b ∉ B := fun hm =>
        hh10 ((borel_conj_mem_iff hb10).mp ((hB _).mp hm))
      simp [hconj_nmem, hh]
  have htriple : Finset.univ.sum (fun g : GL2 s => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
      ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) * (Fintype.card (GL2 s) : ℂ) *
      Finset.univ.sum (fun t : GL2 s =>
        Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t)))) := by
    have hstep1 : Finset.univ.sum (fun g : GL2 s => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
        ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) *
        Finset.univ.sum (fun g : GL2 s =>
          Finset.univ.sum (fun x : GL2 s =>
            Finset.univ.sum (fun y : GL2 s =>
              f ξ (x⁻¹ * g * x) * starRingEnd ℂ (f ξ' (y⁻¹ * g * y))))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [hψ_eq ξ g, hψ_eq ξ' g, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      rw [show ((B.card : ℂ)⁻¹ * ∑ x : GL2 s, f ξ (x⁻¹ * g * x)) *
          ((B.card : ℂ)⁻¹ * ∑ y : GL2 s, starRingEnd ℂ (f ξ' (y⁻¹ * g * y))) =
          ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) *
          ((∑ x : GL2 s, f ξ (x⁻¹ * g * x)) *
            (∑ y : GL2 s, starRingEnd ℂ (f ξ' (y⁻¹ * g * y)))) by ring]
      rw [Finset.sum_mul_sum]
    rw [hstep1]
    have hswap : Finset.univ.sum (fun g : GL2 s =>
          Finset.univ.sum (fun x : GL2 s =>
            Finset.univ.sum (fun y : GL2 s =>
              f ξ (x⁻¹ * g * x) * starRingEnd ℂ (f ξ' (y⁻¹ * g * y))))) =
        Finset.univ.sum (fun x : GL2 s =>
          Finset.univ.sum (fun y : GL2 s =>
            Finset.univ.sum (fun g : GL2 s =>
              f ξ (x⁻¹ * g * x) * starRingEnd ℂ (f ξ' (y⁻¹ * g * y))))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [hswap]
    have hconst : ∀ x : GL2 s,
        Finset.univ.sum (fun y : GL2 s =>
          Finset.univ.sum (fun g : GL2 s =>
            f ξ (x⁻¹ * g * x) * starRingEnd ℂ (f ξ' (y⁻¹ * g * y)))) =
        Finset.univ.sum (fun t : GL2 s =>
          Finset.univ.sum (fun h : GL2 s =>
            f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t)))) := by
      intro x
      refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun t => ?_)).symm
      let eConj : GL2 s ≃ GL2 s :=
        { toFun := fun h => x * h * x⁻¹
          invFun := fun g => x⁻¹ * g * x
          left_inv := fun h => by group
          right_inv := fun g => by group }
      refine Fintype.sum_equiv eConj _ _ (fun h => ?_)
      have h1 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
      have h2 : (x * t)⁻¹ * (x * h * x⁻¹) * (x * t) = t⁻¹ * h * t := by group
      change f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t)) =
        f ξ (x⁻¹ * (x * h * x⁻¹) * x) * starRingEnd ℂ (f ξ' ((x * t)⁻¹ * (x * h * x⁻¹) * (x * t)))
      rw [h1, h2]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hG_ne : (Fintype.card (GL2 s) : ℂ) ≠ 0 := by
    rw [card_GL2 B hB]
    have hs : 2 ≤ s := prime_two_le
    have h2 : 0 < s ^ 2 - 1 := by
      have : 4 ≤ s ^ 2 := by nlinarith
      omega
    have hpos : 0 < s * (s - 1) * (s ^ 2 - 1) :=
      Nat.mul_pos (Nat.mul_pos prime_pos s_sub_one_pos) h2
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hB_card_eq : B.card = s * (s - 1) ^ 2 := card_B B hB
  have hB_ne : (B.card : ℂ) ≠ 0 := by
    rw [hB_card_eq]
    have hpos : 0 < s * (s - 1) ^ 2 := Nat.mul_pos prime_pos (pow_pos s_sub_one_pos 2)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [htriple]
  have hcancel : (Fintype.card (GL2 s) : ℂ)⁻¹ *
      (((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) * (Fintype.card (GL2 s) : ℂ) *
        Finset.univ.sum (fun t : GL2 s =>
          Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t))))) =
      ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) *
        Finset.univ.sum (fun t : GL2 s =>
          Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t)))) := by
    field_simp [hG_ne]
  rw [hcancel, ← Finset.sum_add_sum_compl B]
  -- Part A: inner sum for t ∈ B
  have h_in_B : ∀ t ∈ B,
      Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t))) =
      if ξ = ξ' then (B.card : ℂ) else 0 := by
    intro t ht
    have hstep : Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t))) =
        B.sum (fun h => xiExt ξ (h.val 1 1) * starRingEnd ℂ (xiExt ξ' (h.val 1 1))) := by
      have hcongr : ∀ h : GL2 s, f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t)) =
          if h ∈ B then xiExt ξ (h.val 1 1) * starRingEnd ℂ (xiExt ξ' (h.val 1 1)) else 0 := by
        intro h
        rw [hf_conj ξ' t h ht]
        dsimp only [f]
        split_ifs <;> simp
      simp_rw [hcongr]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hstep]
    have hsum_B : B.sum (fun h => xiExt ξ (h.val 1 1) * starRingEnd ℂ (xiExt ξ' (h.val 1 1))) =
        (Finset.univ : Finset ((ZMod s)ˣ × ZMod s × (ZMod s)ˣ)).sum
          (fun x => ξ x.2.2 * starRingEnd ℂ (ξ' x.2.2)) := by
      symm
      refine Finset.sum_bij
        (fun x _ => mkGL x.1.val x.2.1 0 x.2.2.val (by
          simp [mul_ne_zero x.1.ne_zero x.2.2.ne_zero]))
        (fun x _ => (hB _).mpr (by simp))
        (fun x₁ _ x₂ _ h => by
          have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
          rw [mkGL_00, mkGL_00] at h00
          have h01 := congrArg (fun g : GL2 s => g.val 0 1) h
          rw [mkGL_01, mkGL_01] at h01
          have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
          rw [mkGL_11, mkGL_11] at h11
          exact Prod.ext (Units.ext h00) (Prod.ext h01 (Units.ext h11)))
        (fun g hg => by
          have h10 : g.val 1 0 = 0 := (hB g).mp hg
          obtain ⟨h00, h11⟩ := borel_diag_ne_zero h10
          refine ⟨(Units.mk0 (g.val 0 0) h00, g.val 0 1, Units.mk0 (g.val 1 1) h11),
            Finset.mem_univ _, ?_⟩
          apply gl_ext <;> simp [h10])
        (fun x _ => by
          simp only [mkGL_11, hxiExt, dite_eq_right x.2.2.ne_zero, Units.mk0_val])
    rw [hsum_B, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_zmod, card_zmod_units]
    rw [sum_char_mul_conj ξ ξ']
    split_ifs with h
    · rw [hB_card_eq]
      push_cast
      ring
    · simp
  -- Part B: inner sum for t ∈ Bᶜ
  have h_out_B : ∀ t ∈ Bᶜ,
      Finset.univ.sum (fun h : GL2 s => f ξ h * starRingEnd ℂ (f ξ' (t⁻¹ * h * t))) =
      if ξ = 1 ∧ ξ' = 1 then (((s - 1 : ℕ) : ℂ) * ((s - 1 : ℕ) : ℂ)) else 0 := by
    intro t ht
    have ht10 : t.val 1 0 ≠ 0 := by
      rw [Finset.mem_compl, hB] at ht
      exact ht
    obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := bruhat_decomp ht10
    have hb₂B : b₂ ∈ B := (hB b₂).mpr hb₂
    let eB1 : GL2 s ≃ GL2 s :=
      { toFun := fun h' => b₁ * h' * b₁⁻¹
        invFun := fun h => b₁⁻¹ * h * b₁
        left_inv := fun h' => by group
        right_inv := fun h => by group }
    have hreidx : Finset.univ.sum (fun h : GL2 s =>
          f ξ h * starRingEnd ℂ (f ξ' ((b₁ * wMat s * b₂)⁻¹ * h * (b₁ * wMat s * b₂)))) =
        Finset.univ.sum (fun h' : GL2 s =>
          f ξ h' * starRingEnd ℂ (f ξ' ((wMat s)⁻¹ * h' * wMat s))) := by
      refine (Fintype.sum_equiv eB1 _ _ (fun h' => ?_)).symm
      dsimp only [eB1, Equiv.coe_fn_mk]
      have hleft : f ξ (b₁ * h' * b₁⁻¹) = f ξ h' := by
        have := hf_conj ξ b₁⁻¹ h' ((hB _).mpr (borel_inv hb₁))
        simpa [inv_inv] using this
      have hright_eq : (b₁ * wMat s * b₂)⁻¹ * (b₁ * h' * b₁⁻¹) * (b₁ * wMat s * b₂) =
          b₂⁻¹ * ((wMat s)⁻¹ * h' * wMat s) * b₂ := by group
      rw [hleft, hright_eq, hf_conj ξ' b₂ _ hb₂B]
    rw [hreidx]
    let T : Finset (GL2 s) := Finset.univ.filter (fun h' => h'.val 1 0 = 0 ∧ h'.val 0 1 = 0)
    have hT_sum : Finset.univ.sum (fun h' : GL2 s =>
          f ξ h' * starRingEnd ℂ (f ξ' ((wMat s)⁻¹ * h' * wMat s))) =
        T.sum (fun h' => xiExt ξ (h'.val 1 1) * starRingEnd ℂ (xiExt ξ' (h'.val 0 0))) := by
      have hcongr : ∀ h' : GL2 s,
          f ξ h' * starRingEnd ℂ (f ξ' ((wMat s)⁻¹ * h' * wMat s)) =
          if h' ∈ T then xiExt ξ (h'.val 1 1) * starRingEnd ℂ (xiExt ξ' (h'.val 0 0)) else 0 := by
        intro h'
        obtain ⟨_, _, hw10, hw11⟩ := wMat_conj_val h'
        dsimp only [f]
        by_cases h1 : h' ∈ B
        · by_cases h2 : (wMat s)⁻¹ * h' * wMat s ∈ B
          · have hmem : h' ∈ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(hB h').mp h1, hw10 ▸ (hB _).mp h2⟩
            simp [h1, h2, hmem, hw11]
          · have hnmem : h' ∉ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              intro hT
              exact h2 ((hB _).mpr (by rw [hw10]; exact hT.2))
            simp [h1, h2, hnmem]
        · have hnmem : h' ∉ T := by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hT
            exact h1 ((hB h').mpr hT.1)
          simp [h1, hnmem]
      simp_rw [hcongr]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hT_sum]
    have hdiag_sum : T.sum (fun h' =>
          xiExt ξ (h'.val 1 1) * starRingEnd ℂ (xiExt ξ' (h'.val 0 0))) =
        (Finset.univ : Finset ((ZMod s)ˣ × (ZMod s)ˣ)).sum
          (fun p => ξ p.2 * starRingEnd ℂ (ξ' p.1)) := by
      symm
      refine Finset.sum_bij
        (fun p _ => mkGL p.1.val 0 0 p.2.val (by simp [mul_ne_zero p.1.ne_zero p.2.ne_zero]))
        (fun p _ => by simp [T])
        (fun p₁ _ p₂ _ h => by
          have h00 := congrArg (fun g : GL2 s => g.val 0 0) h
          rw [mkGL_00, mkGL_00] at h00
          have h11 := congrArg (fun g : GL2 s => g.val 1 1) h
          rw [mkGL_11, mkGL_11] at h11
          exact Prod.ext (Units.ext h00) (Units.ext h11))
        (fun g hg => by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          obtain ⟨h00, h11⟩ := borel_diag_ne_zero hg.1
          refine ⟨(Units.mk0 (g.val 0 0) h00, Units.mk0 (g.val 1 1) h11), Finset.mem_univ _, ?_⟩
          apply gl_ext <;> simp [hg.1, hg.2])
        (fun p _ => by
          simp only [mkGL_00, mkGL_11, hxiExt, dite_eq_right p.1.ne_zero,
            dite_eq_right p.2.ne_zero, Units.mk0_val])
    rw [hdiag_sum, Fintype.sum_prod_type]
    have hfact : (Finset.univ : Finset (ZMod s)ˣ).sum (fun a =>
          (Finset.univ : Finset (ZMod s)ˣ).sum (fun d => ξ d * starRingEnd ℂ (ξ' a))) =
        ((Finset.univ : Finset (ZMod s)ˣ).sum (fun d => ξ d)) *
        starRingEnd ℂ ((Finset.univ : Finset (ZMod s)ˣ).sum (fun a => ξ' a)) := by
      rw [map_sum]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
    rw [hfact, sum_char_eq ξ, sum_char_eq ξ']
    by_cases h1 : ξ = 1 <;> by_cases h2 : ξ' = 1 <;> simp [h1, h2]
  -- Combine Part A and Part B
  rw [Finset.sum_congr rfl h_in_B, Finset.sum_congr rfl h_out_B,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rw [card_B_compl B hB, mul_add]
  have hpartA : ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) *
      ((B.card : ℂ) * (if ξ = ξ' then (B.card : ℂ) else 0)) =
      if ξ = ξ' then (1 : ℂ) else 0 := by
    split_ifs
    · field_simp [hB_ne]
    · simp
  have hpartB : ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹) *
      (((s ^ 2 * (s - 1) ^ 2 : ℕ) : ℂ) *
        (if ξ = 1 ∧ ξ' = 1 then ((s - 1 : ℕ) : ℂ) * ((s - 1 : ℕ) : ℂ) else 0)) =
      if ξ = 1 ∧ ξ' = 1 then (1 : ℂ) else 0 := by
    split_ifs
    · have hsq : ((s ^ 2 * (s - 1) ^ 2 : ℕ) : ℂ) * (((s - 1 : ℕ) : ℂ) * ((s - 1 : ℕ) : ℂ)) =
          (B.card : ℂ) * (B.card : ℂ) := by
        rw [hB_card_eq]
        push_cast
        ring
      rw [hsq]
      field_simp [hB_ne]
    · simp
  rw [hpartA, hpartB]

-- Induced permutation character decomposition for N₀
private lemma ind_N0_decomp
    (B N₀ : Finset (GL2 s))
    (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0)
    (hN₀ : ∀ g, g ∈ N₀ ↔ g.val 1 0 = 0 ∧ g.val 1 1 = 1)
    (xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ)
    (hxiExt : ∀ ξ a, xiExt ξ a = if h : a = 0 then 0 else ξ (Units.mk0 a h))
    (ψ : ((ZMod s)ˣ →* ℂ) → GL2 s → ℂ)
    (St : GL2 s → ℂ) (hSt : ∀ g, St g = ψ 1 g - 1)
    (χs : Finset ((ZMod s)ˣ →* ℂ))
    (hχ_mem : ∀ ξ : (ZMod s)ˣ →* ℂ, ξ ∈ χs)
    (hχ_orth : ∀ u : (ZMod s)ˣ, χs.sum (fun ξ => ξ u) = if u = 1 then ((s - 1 : ℕ) : ℂ) else 0)
    (g : GL2 s)
    [DecidablePred (fun x : GL2 s => x⁻¹ * g * x ∈ B)]
    [DecidablePred (fun x : GL2 s => x⁻¹ * g * x ∈ N₀)]
    [DecidableEq ((ZMod s)ˣ →* ℂ)]
    (hψ : ∀ ξ, ψ ξ g = ((B.card : ℂ)⁻¹) *
      (Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ B)).sum
        (fun x => xiExt ξ ((x⁻¹ * g * x).val 1 1))) :
    (((Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ N₀)).card : ℂ) / (N₀.card : ℂ)) =
      1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g) := by
  have hcardB : B.card = s * (s - 1) ^ 2 := card_B B hB
  have hcardN₀ : N₀.card = s * (s - 1) := card_N0 N₀ hN₀
  have hN₀_ne : (N₀.card : ℂ) ≠ 0 := by
    rw [hcardN₀]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos prime_pos s_sub_one_pos))
  have hrhs1 : 1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g) =
      χs.sum (fun ξ => ψ ξ g) := by
    have h1s : 1 + St g = ψ 1 g := by rw [hSt]; ring
    rw [h1s, Finset.add_sum_erase χs (fun ξ => ψ ξ g) (hχ_mem 1)]
  rw [hrhs1]
  simp_rw [hψ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x ∈ Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ B),
      χs.sum (fun ξ => xiExt ξ ((x⁻¹ * g * x).val 1 1)) =
      if x⁻¹ * g * x ∈ N₀ then ((s - 1 : ℕ) : ℂ) else 0 := by
    intro x hx
    have hxB : x⁻¹ * g * x ∈ B := (Finset.mem_filter.mp hx).2
    have h10 : (x⁻¹ * g * x).val 1 0 = 0 := (hB _).mp hxB
    have h11_ne : (x⁻¹ * g * x).val 1 1 ≠ 0 := (borel_diag_ne_zero h10).2
    set u : (ZMod s)ˣ := Units.mk0 ((x⁻¹ * g * x).val 1 1) h11_ne
    have hxi_eq : ∀ ξ : (ZMod s)ˣ →* ℂ, xiExt ξ ((x⁻¹ * g * x).val 1 1) = ξ u := by
      intro ξ
      rw [hxiExt, dite_eq_right h11_ne]
    simp_rw [hxi_eq]
    rw [hχ_orth u]
    have hu_iff : u = 1 ↔ x⁻¹ * g * x ∈ N₀ := by
      rw [hN₀]
      constructor
      · intro hu1
        refine ⟨h10, ?_⟩
        have := congrArg Units.val hu1
        simpa [u] using this
      · rintro ⟨_, h11⟩
        apply Units.ext
        simpa [u] using h11
    by_cases hmem : x⁻¹ * g * x ∈ N₀
    · simp [hmem, hu_iff.mpr hmem]
    · simp [hmem, mt hu_iff.mp hmem]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt_eq :
      (Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ B)).filter (fun x => x⁻¹ * g * x ∈ N₀) =
      Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ N₀) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hxN
    exact (hB _).mpr ((hN₀ _).mp hxN).1
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
  have hBN : (B.card : ℂ) = (N₀.card : ℂ) * ((s - 1 : ℕ) : ℂ) := by
    rw [hcardB, hcardN₀]
    push_cast
    ring
  rw [hBN]
  have hs1_ne : ((s - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s_sub_one_ne_zero
  field_simp [hN₀_ne, hs1_ne]

-- Littlewood norm lower bound
private lemma littlewood_lower_bound
    (B N₀ : Finset (GL2 s))
    (hB : ∀ g, g ∈ B ↔ g.val 1 0 = 0)
    (hN₀ : ∀ g, g ∈ N₀ ↔ g.val 1 0 = 0 ∧ g.val 1 1 = 1)
    (ψ : ((ZMod s)ˣ →* ℂ) → GL2 s → ℂ)
    (St : GL2 s → ℂ)
    (χs : Finset ((ZMod s)ˣ →* ℂ))
    [DecidableEq ((ZMod s)ˣ →* ℂ)]
    [∀ g : GL2 s, DecidablePred (fun x : GL2 s => x⁻¹ * g * x ∈ N₀)]
    (hdecomp : ∀ g : GL2 s,
      (((Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ N₀)).card : ℂ) / (N₀.card : ℂ)) =
        1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g))
    (f : GL2 s → ℝ)
    (hf : ∀ g : GL2 s, Matrix.det (g.val - 1) = 0 → 1 ≤ f g) :
    let μ : ℝ := ((Fintype.card (GL2 s) : ℝ)⁻¹) * Finset.univ.sum f
    (s : ℝ) * (1 - μ) ≤
      (s : ℝ) * ‖((Fintype.card (GL2 s) : ℂ)⁻¹) *
        Finset.univ.sum (fun g : GL2 s => (f g : ℂ) * starRingEnd ℂ (St g))‖ +
      (χs.erase 1).sum (fun ξ =>
        ((s + 1 : ℕ) : ℝ) * ‖((Fintype.card (GL2 s) : ℂ)⁻¹) *
          Finset.univ.sum (fun g : GL2 s => (f g : ℂ) * starRingEnd ℂ (ψ ξ g))‖) := by
  intro μ
  have hcardG : Fintype.card (GL2 s) = s * (s - 1) * (s ^ 2 - 1) := card_GL2 B hB
  have hcardN₀ : N₀.card = s * (s - 1) := card_N0 N₀ hN₀
  let Φ : GL2 s → ℝ := fun g =>
    ((Finset.univ.filter (fun x : GL2 s => x⁻¹ * g * x ∈ N₀)).card : ℝ) / (N₀.card : ℝ)
  have hN₀_pos : (0 : ℝ) < (N₀.card : ℝ) := by
    rw [hcardN₀]
    exact Nat.cast_pos.mpr (Nat.mul_pos prime_pos s_sub_one_pos)
  have hG_pos : (0 : ℝ) < (Fintype.card (GL2 s) : ℝ) := by
    rw [hcardG]
    have hs : 2 ≤ s := prime_two_le
    have h2 : 0 < s ^ 2 - 1 := by
      have : 4 ≤ s ^ 2 := by nlinarith
      omega
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos prime_pos s_sub_one_pos) h2)
  have havg_ge : (1 : ℝ) ≤ ((Fintype.card (GL2 s) : ℝ)⁻¹) *
      Finset.univ.sum (fun g : GL2 s => f g * Φ g) := by
    have hsum_eq : Finset.univ.sum (fun g : GL2 s => f g * Φ g) =
        ((N₀.card : ℝ)⁻¹) *
        Finset.univ.sum (fun x : GL2 s => N₀.sum (fun n => f (x * n * x⁻¹))) := by
      have h1 : Finset.univ.sum (fun g : GL2 s => f g * Φ g) =
          ((N₀.card : ℝ)⁻¹) *
          Finset.univ.sum (fun g : GL2 s =>
            Finset.univ.sum (fun x : GL2 s => if x⁻¹ * g * x ∈ N₀ then f g else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp only [Φ]
        ring
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun n _ => x * n * x⁻¹)
        (fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : x⁻¹ * (x * n * x⁻¹) * x = n := by group
          rwa [this])
        (fun n₁ _ n₂ _ h => by
          have := congrArg (fun g => x⁻¹ * g * x) h
          simpa [mul_assoc] using this)
        (fun g hg => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨x⁻¹ * g * x, hg, by group⟩)
        (fun n _ => rfl)).symm
    rw [hsum_eq]
    have hinner_ge : ∀ x : GL2 s, (N₀.card : ℝ) ≤ N₀.sum (fun n => f (x * n * x⁻¹)) := by
      intro x
      calc (N₀.card : ℝ) = N₀.sum (fun _ => (1 : ℝ)) := by simp
        _ ≤ N₀.sum (fun n => f (x * n * x⁻¹)) := by
          refine Finset.sum_le_sum (fun n hn => hf (x * n * x⁻¹) ?_)
          obtain ⟨h10, h11⟩ := (hN₀ n).mp hn
          have hdet_n : Matrix.det (n.val - 1) = 0 := by
            rw [Matrix.det_fin_two]
            simp [h10, h11]
          have hconj_sub : (x * n * x⁻¹).val - 1 = x.val * (n.val - 1) * x⁻¹.val := by
            change x.val * n.val * x⁻¹.val - 1 = x.val * (n.val - 1) * x⁻¹.val
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            have hxmul : x.val * x⁻¹.val = 1 := by
              change (x * x⁻¹).val = (1 : GL2 s).val
              rw [mul_inv_cancel]
            rw [hxmul]
          rw [hconj_sub, Matrix.det_mul, Matrix.det_mul, hdet_n, mul_zero, zero_mul]
    have htot_ge : (Fintype.card (GL2 s) : ℝ) * (N₀.card : ℝ) ≤
        Finset.univ.sum (fun x : GL2 s => N₀.sum (fun n => f (x * n * x⁻¹))) := by
      calc (Fintype.card (GL2 s) : ℝ) * (N₀.card : ℝ)
          = Finset.univ.sum (fun _ : GL2 s => (N₀.card : ℝ)) := by simp
        _ ≤ Finset.univ.sum (fun x : GL2 s => N₀.sum (fun n => f (x * n * x⁻¹))) :=
          Finset.sum_le_sum (fun x _ => hinner_ge x)
    have hdiv : (1 : ℝ) ≤ ((Fintype.card (GL2 s) : ℝ)⁻¹) *
        (((N₀.card : ℝ)⁻¹) * ((Fintype.card (GL2 s) : ℝ) * (N₀.card : ℝ))) := by
      have hGne : (Fintype.card (GL2 s) : ℝ) ≠ 0 := ne_of_gt hG_pos
      have hNne : (N₀.card : ℝ) ≠ 0 := ne_of_gt hN₀_pos
      field_simp [hGne, hNne]
      exact le_rfl
    calc (1 : ℝ)
        ≤ ((Fintype.card (GL2 s) : ℝ)⁻¹) *
            (((N₀.card : ℝ)⁻¹) * ((Fintype.card (GL2 s) : ℝ) * (N₀.card : ℝ))) := hdiv
      _ ≤ ((Fintype.card (GL2 s) : ℝ)⁻¹) * (((N₀.card : ℝ)⁻¹) *
            Finset.univ.sum (fun x : GL2 s => N₀.sum (fun n => f (x * n * x⁻¹)))) := by
          gcongr
  let ISt : ℂ := ((Fintype.card (GL2 s) : ℂ)⁻¹) *
    Finset.univ.sum (fun g : GL2 s => (f g : ℂ) * starRingEnd ℂ (St g))
  let Iψ : ((ZMod s)ˣ →* ℂ) → ℂ := fun ξ => ((Fintype.card (GL2 s) : ℂ)⁻¹) *
    Finset.univ.sum (fun g : GL2 s => (f g : ℂ) * starRingEnd ℂ (ψ ξ g))
  have hΦ_conj : ∀ g : GL2 s, (Φ g : ℂ) =
      1 + starRingEnd ℂ (St g) + (χs.erase 1).sum (fun ξ => starRingEnd ℂ (ψ ξ g)) := by
    intro g
    have hcast : (Φ g : ℂ) = 1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g) := by
      dsimp only [Φ]
      push_cast
      exact hdecomp g
    have hconj := congrArg (starRingEnd ℂ) hcast
    simp only [Complex.conj_ofReal, map_add, map_one, map_sum] at hconj
    exact hconj
  have hcomplex_eq :
      ((((Fintype.card (GL2 s) : ℝ)⁻¹) *
        Finset.univ.sum (fun g : GL2 s => f g * Φ g) : ℝ) : ℂ) =
      (μ : ℂ) + ISt + (χs.erase 1).sum Iψ := by
    push_cast
    simp_rw [hΦ_conj]
    dsimp only [μ, ISt, Iψ]
    push_cast
    have h1 : ∀ g : GL2 s, (f g : ℂ) * (1 + starRingEnd ℂ (St g) +
          (χs.erase 1).sum (fun ξ => starRingEnd ℂ (ψ ξ g))) =
        (f g : ℂ) + (f g : ℂ) * starRingEnd ℂ (St g) +
          (χs.erase 1).sum (fun ξ => (f g : ℂ) * starRingEnd ℂ (ψ ξ g)) := by
      intro g
      rw [mul_add, mul_add, mul_one, Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := χs.erase 1), mul_add, mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  have hre_eq : ((Fintype.card (GL2 s) : ℝ)⁻¹) * Finset.univ.sum (fun g : GL2 s => f g * Φ g) =
      μ + ISt.re + (χs.erase 1).sum (fun ξ => (Iψ ξ).re) := by
    have := congrArg Complex.re hcomplex_eq
    simpa [Complex.ofReal_re, Complex.add_re, Complex.re_sum] using this
  have h1_sub_mu : 1 - μ ≤ ‖ISt‖ + (χs.erase 1).sum (fun ξ => ‖Iψ ξ‖) := by
    have hle1 : 1 - μ ≤ ISt.re + (χs.erase 1).sum (fun ξ => (Iψ ξ).re) := by linarith
    have hle2 : ISt.re + (χs.erase 1).sum (fun ξ => (Iψ ξ).re) ≤
        ‖ISt‖ + (χs.erase 1).sum (fun ξ => ‖Iψ ξ‖) := by
      refine add_le_add (Complex.re_le_norm ISt) ?_
      exact Finset.sum_le_sum (fun ξ _ => Complex.re_le_norm (Iψ ξ))
    exact le_trans hle1 hle2
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  calc (s : ℝ) * (1 - μ)
      ≤ (s : ℝ) * (‖ISt‖ + (χs.erase 1).sum (fun ξ => ‖Iψ ξ‖)) :=
        mul_le_mul_of_nonneg_left h1_sub_mu hs_nonneg
    _ = (s : ℝ) * ‖ISt‖ + (χs.erase 1).sum (fun ξ => (s : ℝ) * ‖Iψ ξ‖) := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ (s : ℝ) * ‖ISt‖ + (χs.erase 1).sum (fun ξ => ((s + 1 : ℕ) : ℝ) * ‖Iψ ξ‖) := by
        refine add_le_add le_rfl ?_
        refine Finset.sum_le_sum (fun ξ _ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast Nat.le_succ s

private lemma main_with_dec (s : ℕ) [Fact (Nat.Prime s)]
    (dFin2 : DecidableEq (Fin 2))
    (fG : letI : DecidableEq (Fin 2) := dFin2
      Fintype (Matrix.GeneralLinearGroup (Fin 2) (ZMod s))) :
    letI := Classical.propDecidable
    letI : DecidableEq (Fin 2) := dFin2
    let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)
    letI : Fintype G := fG
    let B : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0)
    let N₀ : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0 ∧ g.val 1 1 = 1)
    let xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ := fun ξ a =>
      if h : a = 0 then 0 else ξ (Units.mk0 a h)
    let ψ : ((ZMod s)ˣ →* ℂ) → G → ℂ := fun ξ g =>
      ((B.card : ℂ)⁻¹) *
        (Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ B)).sum
          (fun x => xiExt ξ ((x⁻¹ * g * x).val 1 1))
    let St : G → ℂ := fun g => ψ 1 g - 1
    Fintype.card G = s * (s - 1) * (s ^ 2 - 1) ∧
    B.card = s * (s - 1) ^ 2 ∧
    N₀.card = s * (s - 1) ∧
    (Finset.univ.filter (fun g : G => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)).card =
      s ^ 3 - 2 * s - 1 ∧
    St 1 = (s : ℂ) ∧
    (∀ ξ : (ZMod s)ˣ →* ℂ, ψ ξ 1 = ((s + 1 : ℕ) : ℂ)) ∧
    (∀ ξ ξ' : (ZMod s)ˣ →* ℂ,
      ((Fintype.card G : ℂ)⁻¹) *
        Finset.univ.sum (fun g : G => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
      (if ξ = ξ' then (1 : ℂ) else 0) + (if ξ = 1 ∧ ξ' = 1 then (1 : ℂ) else 0)) ∧
    (∃ χs : Finset ((ZMod s)ˣ →* ℂ),
      χs.card = s - 1 ∧
      (∀ ξ : (ZMod s)ˣ →* ℂ, ξ ∈ χs) ∧
      (∀ g : G,
        (((Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ N₀)).card : ℂ) / (N₀.card : ℂ)) =
          1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g)) ∧
      (∀ f : G → ℝ,
        (∀ g : G, Matrix.det (g.val - 1) = 0 → 1 ≤ f g) →
        let μ : ℝ := ((Fintype.card G : ℝ)⁻¹) * Finset.univ.sum f
        (s : ℝ) * (1 - μ) ≤
          (s : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
            Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (St g))‖ +
          (χs.erase 1).sum (fun ξ =>
            ((s + 1 : ℕ) : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
              Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (ψ ξ g))‖))) := by
  obtain rfl : dFin2 = instDecidableEqFin 2 := Subsingleton.elim _ _
  obtain rfl : fG = stdFintypeGL2 s := Subsingleton.elim _ _
  intro G B N₀ xiExt ψ St
  have hB : ∀ g : G, g ∈ B ↔ g.val 1 0 = 0 := fun g => by simp [B]
  have hN₀ : ∀ g : G, g ∈ N₀ ↔ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := fun g => by simp [N₀]
  have hxiExt : ∀ (ξ : (ZMod s)ˣ →* ℂ) (a : ZMod s),
      xiExt ξ a = if h : a = 0 then 0 else ξ (Units.mk0 a h) := by
    intro ξ a
    dsimp only [xiExt]
    by_cases ha : a = 0 <;> simp [ha]
  have hpsi1 : ∀ ξ : (ZMod s)ˣ →* ℂ, ψ ξ 1 = ((s + 1 : ℕ) : ℂ) :=
    fun ξ => @psi_one_eq s _ B hB xiExt hxiExt ψ
      (fun _ => Classical.propDecidable _) (fun _ => rfl) ξ
  have hSt1 : St 1 = (s : ℂ) := by
    dsimp only [St]
    rw [hpsi1 1]
    push_cast
    ring
  refine ⟨card_GL2 B hB, card_B B hB, card_N0 N₀ hN₀,
    @card_rank_one_defect s _ (fun _ => Classical.propDecidable _), hSt1, hpsi1, ?_, ?_⟩
  · intro ξ ξ'
    exact @bruhat_mackey_inner s _ B hB xiExt hxiExt ψ
      (fun _ _ => Classical.propDecidable _) (fun _ _ => rfl) ξ ξ'
      (Classical.propDecidable _) (Classical.propDecidable _)
  · obtain ⟨χs, hχ_card, hχ_mem, hχ_orth⟩ := exists_all_chars (s := s)
    have hdecomp : ∀ g : G,
        (((@Finset.filter G (fun x : G => x⁻¹ * g * x ∈ N₀)
            (fun _ => Classical.propDecidable _) Finset.univ).card : ℂ) / (N₀.card : ℂ)) =
          1 + St g +
          (@Finset.erase _ (fun _ _ => Classical.propDecidable _) χs 1).sum (fun ξ => ψ ξ g) :=
      fun g => @ind_N0_decomp s _ B N₀ hB hN₀ xiExt hxiExt ψ St
        (fun _ => rfl) χs hχ_mem hχ_orth g
        (fun _ => Classical.propDecidable _)
        (fun _ => Classical.propDecidable _)
        (fun _ _ => Classical.propDecidable _)
        (fun _ => rfl)
    refine ⟨χs, hχ_card, hχ_mem, hdecomp, ?_⟩
    intro f hf
    exact @littlewood_lower_bound s _ B N₀ hB hN₀ ψ St χs
      (fun _ _ => Classical.propDecidable _)
      (fun _ _ => Classical.propDecidable _)
      hdecomp f hf

end Helpers

end Ms14Gl2Proof

theorem Conjectures.Erdos.Ms14Gl2BruhatMackeyAndLittlewoodCost : (letI := Classical.propDecidable;
∀ (s : ℕ) [Fact (Nat.Prime s)],
  let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod s)
  let B : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0)
  let N₀ : Finset G := Finset.univ.filter (fun g => g.val 1 0 = 0 ∧ g.val 1 1 = 1)
  let xiExt : ((ZMod s)ˣ →* ℂ) → ZMod s → ℂ := fun ξ a =>
    if h : a = 0 then 0 else ξ (Units.mk0 a h)
  let ψ : ((ZMod s)ˣ →* ℂ) → G → ℂ := fun ξ g =>
    ((B.card : ℂ)⁻¹) *
      (Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ B)).sum
        (fun x => xiExt ξ ((x⁻¹ * g * x).val 1 1))
  let St : G → ℂ := fun g => ψ 1 g - 1
  Fintype.card G = s * (s - 1) * (s ^ 2 - 1) ∧
  B.card = s * (s - 1) ^ 2 ∧
  N₀.card = s * (s - 1) ∧
  (Finset.univ.filter (fun g : G => g ≠ 1 ∧ Matrix.det (g.val - 1) = 0)).card =
    s ^ 3 - 2 * s - 1 ∧
  St 1 = (s : ℂ) ∧
  (∀ ξ : (ZMod s)ˣ →* ℂ, ψ ξ 1 = ((s + 1 : ℕ) : ℂ)) ∧
  (∀ ξ ξ' : (ZMod s)ˣ →* ℂ,
    ((Fintype.card G : ℂ)⁻¹) *
      Finset.univ.sum (fun g : G => ψ ξ g * starRingEnd ℂ (ψ ξ' g)) =
    (if ξ = ξ' then (1 : ℂ) else 0) + (if ξ = 1 ∧ ξ' = 1 then (1 : ℂ) else 0)) ∧
  (∃ χs : Finset ((ZMod s)ˣ →* ℂ),
    χs.card = s - 1 ∧
    (∀ ξ : (ZMod s)ˣ →* ℂ, ξ ∈ χs) ∧
    (∀ g : G,
      (((Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ N₀)).card : ℂ) / (N₀.card : ℂ)) =
        1 + St g + (χs.erase 1).sum (fun ξ => ψ ξ g)) ∧
    (∀ f : G → ℝ,
      (∀ g : G, Matrix.det (g.val - 1) = 0 → 1 ≤ f g) →
      let μ : ℝ := ((Fintype.card G : ℝ)⁻¹) * Finset.univ.sum f
      (s : ℝ) * (1 - μ) ≤
        (s : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
          Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (St g))‖ +
        (χs.erase 1).sum (fun ξ =>
          ((s + 1 : ℕ) : ℝ) * ‖((Fintype.card G : ℂ)⁻¹) *
            Finset.univ.sum (fun g : G => (f g : ℂ) * starRingEnd ℂ (ψ ξ g))‖)))) := by
  intro s hs
  exact Ms14Gl2Proof.main_with_dec s
    (fun a b => Classical.propDecidable (a = b))
    (letI := Classical.propDecidable; inferInstance)
