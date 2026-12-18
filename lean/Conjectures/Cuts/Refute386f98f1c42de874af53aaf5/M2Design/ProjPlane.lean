import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Projective Plane PG(2, 64) and Fano Complements

Helper submodule for `M2Design`:
1. Parametric normalized coordinates for `PG(2, F)` over any finite field `F`,
   proving `|PGPt F| = q^2 + q + 1`, line size `q + 1`, point degree `q + 1`,
   and unique intersection of distinct lines (via the 3D cross product).
2. Instantiation at `F64 = GaloisField 2 6` (`q = 64`, `v = 4161`, `q + 1 = 65`).
3. Explicit Fano plane complements `D_0, ..., D_6 ⊆ Fin 7` verified by `decide`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design

section ProjectivePlaneField

/-- Normalized representatives of points (and dually lines) of `PG(2, F)`.
    - `inl (x, y)` represents `(1, x, y)`
    - `inr (inl y)` represents `(0, 1, y)`
    - `inr (inr ())` represents `(0, 0, 1)` -/
abbrev PGPt (F : Type) : Type := (F × F) ⊕ (F ⊕ Unit)

variable {F : Type} [Field F]

/-- Canonical 3-vector representative of a projective point/line. -/
def pgVec : PGPt F → F × F × F
  | Sum.inl (x, y) => (1, x, y)
  | Sum.inr (Sum.inl y) => (0, 1, y)
  | Sum.inr (Sum.inr ()) => (0, 0, 1)

/-- Standard dot product on `F^3`. -/
def dot3 (u v : F × F × F) : F :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Standard cross product on `F^3`. -/
def cross3 (u v : F × F × F) : F × F × F :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

lemma pgVec_ne_zero (p : PGPt F) : pgVec p ≠ (0, 0, 0) := by
  rcases p with ⟨x, y⟩ | y | ⟨⟩
  · intro h; exact one_ne_zero (congrArg Prod.fst h)
  · intro h; exact one_ne_zero (congrArg (fun t : F × F × F => t.2.1) h)
  · intro h; exact one_ne_zero (congrArg (fun t : F × F × F => t.2.2) h)

lemma dot3_comm (u v : F × F × F) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_smul_left (c : F) (u v : F × F × F) :
    dot3 (c * u.1, c * u.2.1, c * u.2.2) v = c * dot3 u v := by
  simp only [dot3]; ring

lemma dot3_cross3_left (u v : F × F × F) : dot3 (cross3 u v) u = 0 := by
  simp only [dot3, cross3]; ring

lemma dot3_cross3_right (u v : F × F × F) : dot3 (cross3 u v) v = 0 := by
  simp only [dot3, cross3]; ring

lemma cross3_ne_zero_of_ne {p q : PGPt F} (hne : p ≠ q) :
    cross3 (pgVec p) (pgVec q) ≠ (0, 0, 0) := by
  intro h0
  have h1 : (cross3 (pgVec p) (pgVec q)).1 = 0 := congrArg Prod.fst h0
  have h2 : (cross3 (pgVec p) (pgVec q)).2.1 = 0 := congrArg (fun t : F × F × F => t.2.1) h0
  have h3 : (cross3 (pgVec p) (pgVec q)).2.2 = 0 := congrArg (fun t : F × F × F => t.2.2) h0
  apply hne
  rcases p with ⟨x1, y1⟩ | y1 | ⟨⟩ <;> rcases q with ⟨x2, y2⟩ | y2 | ⟨⟩ <;>
    simp only [pgVec, cross3] at h1 h2 h3
  · have hx : x1 = x2 := by linear_combination -h3
    have hy : y1 = y2 := by linear_combination h2
    subst hx; subst hy; rfl
  · exfalso; exact one_ne_zero (by linear_combination h3 : (1 : F) = 0)
  · exfalso; exact one_ne_zero (by linear_combination -h2 : (1 : F) = 0)
  · exfalso; exact one_ne_zero (by linear_combination -h3 : (1 : F) = 0)
  · have hy : y1 = y2 := by linear_combination -h1
    subst hy; rfl
  · exfalso; exact one_ne_zero (by linear_combination h1 : (1 : F) = 0)
  · exfalso; exact one_ne_zero (by linear_combination h2 : (1 : F) = 0)
  · exfalso; exact one_ne_zero (by linear_combination -h1 : (1 : F) = 0)
  · rfl

lemma eq_smul_cross3_of_orth {u v w : F × F × F}
    (hu : dot3 w u = 0) (hv : dot3 w v = 0) (hc : cross3 u v ≠ (0, 0, 0)) :
    ∃ c : F, w = (c * (cross3 u v).1, c * (cross3 u v).2.1, c * (cross3 u v).2.2) := by
  set k := cross3 u v with hk_def
  have h12 : w.1 * k.2.1 = w.2.1 * k.1 := by
    simp only [hk_def, cross3]
    simp only [dot3] at hu hv
    linear_combination u.2.2 * hv - v.2.2 * hu
  have h13 : w.1 * k.2.2 = w.2.2 * k.1 := by
    simp only [hk_def, cross3]
    simp only [dot3] at hu hv
    linear_combination v.2.1 * hu - u.2.1 * hv
  have h23 : w.2.1 * k.2.2 = w.2.2 * k.2.1 := by
    simp only [hk_def, cross3]
    simp only [dot3] at hu hv
    linear_combination u.1 * hv - v.1 * hu
  by_cases hk1 : k.1 = 0
  · by_cases hk2 : k.2.1 = 0
    · have hk3 : k.2.2 ≠ 0 := by
        intro hk3
        apply hc
        rcases k with ⟨a, b, c⟩
        simp only at hk1 hk2 hk3
        subst hk1; subst hk2; subst hk3; rfl
      refine ⟨w.2.2 / k.2.2, ?_⟩
      rcases w with ⟨w1, w2, w3⟩
      simp only at h13 h23 ⊢
      refine Prod.ext ?_ (Prod.ext ?_ (by field_simp [hk3]))
      · rw [hk1, mul_zero] at h13 ⊢
        exact (mul_eq_zero.mp h13).resolve_right hk3
      · rw [hk2, mul_zero] at h23 ⊢
        exact (mul_eq_zero.mp h23).resolve_right hk3
    · refine ⟨w.2.1 / k.2.1, ?_⟩
      rcases w with ⟨w1, w2, w3⟩
      simp only at h12 h23 ⊢
      refine Prod.ext ?_ (Prod.ext (by field_simp [hk2]) ?_)
      · rw [hk1, mul_zero] at h12 ⊢
        exact (mul_eq_zero.mp h12).resolve_right hk2
      · field_simp [hk2]; linear_combination -h23
  · refine ⟨w.1 / k.1, ?_⟩
    rcases w with ⟨w1, w2, w3⟩
    simp only at h12 h13 ⊢
    refine Prod.ext (by field_simp [hk1]) (Prod.ext ?_ ?_)
    · field_simp [hk1]; linear_combination -h12
    · field_simp [hk1]; linear_combination -h13

/-- Incidence relation of `PG(2, F)`. -/
def pgInc (p l : PGPt F) : Prop :=
  dot3 (pgVec p) (pgVec l) = 0

lemma pgInc_comm (p l : PGPt F) : pgInc p l ↔ pgInc l p := by
  simp [pgInc, dot3_comm]

end ProjectivePlaneField

section ProjectivePlaneDec

variable {F : Type} [Field F] [DecidableEq F]

/-- Normalize a nonzero 3-vector to its unique `PGPt F` representative. -/
def pgNormalize (v : F × F × F) : PGPt F :=
  if v.1 ≠ 0 then Sum.inl (v.2.1 / v.1, v.2.2 / v.1)
  else if v.2.1 ≠ 0 then Sum.inr (Sum.inl (v.2.2 / v.2.1))
  else Sum.inr (Sum.inr ())

lemma pgNormalize_pgVec (p : PGPt F) : pgNormalize (pgVec p) = p := by
  rcases p with ⟨x, y⟩ | y | ⟨⟩ <;> simp [pgVec, pgNormalize]

lemma pgNormalize_smul {c : F} (hc : c ≠ 0) (v : F × F × F) :
    pgNormalize (c * v.1, c * v.2.1, c * v.2.2) = pgNormalize v := by
  unfold pgNormalize
  by_cases h1 : v.1 = 0
  · simp only [h1, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h2 : v.2.1 = 0
    · simp only [h2, mul_zero, not_true_eq_false, ↓reduceIte]
    · have hc2 : c * v.2.1 ≠ 0 := mul_ne_zero hc h2
      simp only [h2, hc2, not_false_eq_true, ↓reduceIte]
      congr 2
      field_simp [hc, h2]
  · have hc1 : c * v.1 ≠ 0 := mul_ne_zero hc h1
    simp only [h1, hc1, ne_eq, not_false_eq_true, ↓reduceIte]
    congr 1
    ext <;> field_simp [hc, h1]

lemma pgVec_normalize_eq_smul {v : F × F × F} (hv : v ≠ (0, 0, 0)) :
    ∃ c : F, c ≠ 0 ∧ pgVec (pgNormalize v) = (c * v.1, c * v.2.1, c * v.2.2) := by
  unfold pgNormalize
  by_cases h1 : v.1 = 0
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h2 : v.2.1 = 0
    · simp only [h2, not_true_eq_false, ↓reduceIte]
      have h3 : v.2.2 ≠ 0 := by
        intro h3
        apply hv
        rcases v with ⟨v1, v2, v3⟩
        simp only at h1 h2 h3
        subst h1; subst h2; subst h3; rfl
      refine ⟨v.2.2⁻¹, inv_ne_zero h3, ?_⟩
      simp [pgVec, inv_mul_cancel₀ h3]
    · simp only [h2, not_false_eq_true, ↓reduceIte]
      refine ⟨v.2.1⁻¹, inv_ne_zero h2, ?_⟩
      simp [pgVec, inv_mul_cancel₀ h2, div_eq_inv_mul]
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
    refine ⟨v.1⁻¹, inv_ne_zero h1, ?_⟩
    simp [pgVec, inv_mul_cancel₀ h1, div_eq_inv_mul]

instance instDecidablePGInc (p l : PGPt F) : Decidable (pgInc p l) :=
  inferInstanceAs (Decidable (dot3 (pgVec p) (pgVec l) = 0))

end ProjectivePlaneDec

section ProjectivePlaneFinite

lemma card_pgPt (F : Type) [Fintype F] :
    Fintype.card (PGPt F) = Fintype.card F * Fintype.card F + Fintype.card F + 1 := by
  simp [PGPt, Fintype.card_sum, Fintype.card_prod]
  ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The set of points on line `l` in `PG(2, F)`. -/
def pgLine (l : PGPt F) : Finset (PGPt F) :=
  Finset.univ.filter (fun p => pgInc p l)

lemma mem_pgLine (p l : PGPt F) : p ∈ pgLine l ↔ pgInc p l := by
  simp [pgLine]

/-- Any two distinct lines intersect in a unique point. -/
lemma pgLine_inter_eq_singleton {l₁ l₂ : PGPt F} (hne : l₁ ≠ l₂) :
    pgLine l₁ ∩ pgLine l₂ = {pgNormalize (cross3 (pgVec l₁) (pgVec l₂))} := by
  let k := cross3 (pgVec l₁) (pgVec l₂)
  have hk : k ≠ (0, 0, 0) := cross3_ne_zero_of_ne hne
  ext p
  simp only [Finset.mem_inter, mem_pgLine, Finset.mem_singleton, pgInc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_smul_cross3_of_orth h1 h2 hk with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro hcz
      apply pgVec_ne_zero p
      rw [hc, hcz]
      simp
    rw [← pgNormalize_pgVec p, hc, pgNormalize_smul hc0]
  · rintro rfl
    rcases pgVec_normalize_eq_smul hk with ⟨c, _, hc⟩
    rw [hc, dot3_smul_left, dot3_smul_left]
    simp [k, dot3_cross3_left, dot3_cross3_right]

lemma card_pgLine_inter_ne {l₁ l₂ : PGPt F} (hne : l₁ ≠ l₂) :
    (pgLine l₁ ∩ pgLine l₂).card = 1 := by
  rw [pgLine_inter_eq_singleton hne, Finset.card_singleton]

/-- Every line of `PG(2, F)` has exactly `q + 1` points. -/
lemma card_pgLine (l : PGPt F) : (pgLine l).card = Fintype.card F + 1 := by
  have hbij : ∀ (f : Option F → PGPt F),
      Function.Injective f →
      (∀ p : PGPt F, p ∈ pgLine l ↔ ∃ x : Option F, f x = p) →
      (pgLine l).card = Fintype.card F + 1 := by
    intro f hfinj hiff
    have heq : pgLine l = Finset.univ.image f := by
      ext p
      rw [hiff, Finset.mem_image]
      simp
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_option]
  rcases l with ⟨a, b⟩ | b | ⟨⟩
  · by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        refine hbij (fun x => match x with
          | some t => Sum.inr (Sum.inl t)
          | none => Sum.inr (Sum.inr ())) ?_ ?_
        · rintro (none | t1) (none | t2) h
          · rfl
          · simp at h
          · simp at h
          · simp at h; rw [h]
        · intro p
          rcases p with ⟨x, y⟩ | y | ⟨⟩
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro h; exfalso; exact one_ne_zero (by linear_combination h : (1 : F) = 0)
            · rintro ⟨none | t, ht⟩ <;> simp at ht
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro _; exact ⟨some y, rfl⟩
            · intro _; ring
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro _; exact ⟨none, rfl⟩
            · intro _; ring
      · refine hbij (fun x => match x with
          | some t => Sum.inl (-a⁻¹, t)
          | none => Sum.inr (Sum.inr ())) ?_ ?_
        · rintro (none | t1) (none | t2) h
          · rfl
          · simp at h
          · simp at h
          · simp at h; rw [h]
        · intro p
          rcases p with ⟨x, y⟩ | y | ⟨⟩
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro h
              refine ⟨some y, ?_⟩
              simp only [Sum.inl.injEq, Prod.mk.injEq, and_true]
              have hx : 1 + x * a = 0 := by linear_combination h
              field_simp [ha]
              linear_combination -hx
            · rintro ⟨none | t, ht⟩
              · simp at ht
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
                rcases ht with ⟨rfl, rfl⟩
                field_simp [ha]
                ring
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro h; exfalso; apply ha; linear_combination h
            · rintro ⟨none | t, ht⟩ <;> simp at ht
          · simp only [mem_pgLine, pgInc, pgVec, dot3]
            constructor
            · intro _; exact ⟨none, rfl⟩
            · intro _; ring
    · refine hbij (fun x => match x with
        | some t => Sum.inl (t, -(1 + a * t) / b)
        | none => Sum.inr (Sum.inl (-a / b))) ?_ ?_
      · rintro (none | t1) (none | t2) h
        · rfl
        · simp at h
        · simp at h
        · simp at h; rw [h.1]
      · intro p
        rcases p with ⟨x, y⟩ | y | ⟨⟩
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h
            refine ⟨some x, ?_⟩
            simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
            field_simp [hb]
            linear_combination -h
          · rintro ⟨none | t, ht⟩
            · simp at ht
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl⟩
              field_simp [hb]
              ring
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h
            refine ⟨none, ?_⟩
            simp only [Sum.inr.injEq, Sum.inl.injEq]
            field_simp [hb]
            linear_combination -h
          · rintro ⟨none | t, ht⟩
            · simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
              subst ht
              field_simp [hb]
              ring
            · simp at ht
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h; exfalso; apply hb; linear_combination h
          · rintro ⟨none | t, ht⟩ <;> simp at ht
  · by_cases hb : b = 0
    · subst hb
      refine hbij (fun x => match x with
        | some t => Sum.inl (0, t)
        | none => Sum.inr (Sum.inr ())) ?_ ?_
      · rintro (none | t1) (none | t2) h
        · rfl
        · simp at h
        · simp at h
        · simp at h; rw [h]
      · intro p
        rcases p with ⟨x, y⟩ | y | ⟨⟩
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h
            refine ⟨some y, ?_⟩
            simp only [Sum.inl.injEq, Prod.mk.injEq, and_true]
            linear_combination -h
          · rintro ⟨none | t, ht⟩
            · simp at ht
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl⟩; ring
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h; exfalso; exact one_ne_zero (by linear_combination h : (1 : F) = 0)
          · rintro ⟨none | t, ht⟩ <;> simp at ht
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro _; exact ⟨none, rfl⟩
          · intro _; ring
    · refine hbij (fun x => match x with
        | some t => Sum.inl (-b * t, t)
        | none => Sum.inr (Sum.inl (-b⁻¹))) ?_ ?_
      · rintro (none | t1) (none | t2) h
        · rfl
        · simp at h
        · simp at h
        · simp at h; rw [h.2]
      · intro p
        rcases p with ⟨x, y⟩ | y | ⟨⟩
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h
            refine ⟨some y, ?_⟩
            simp only [Sum.inl.injEq, Prod.mk.injEq, and_true]
            linear_combination -h
          · rintro ⟨none | t, ht⟩
            · simp at ht
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
              rcases ht with ⟨rfl, rfl⟩; ring
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h
            refine ⟨none, ?_⟩
            simp only [Sum.inr.injEq, Sum.inl.injEq]
            field_simp [hb]
            linear_combination -h
          · rintro ⟨none | t, ht⟩
            · simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
              subst ht; field_simp [hb]; ring
            · simp at ht
        · simp only [mem_pgLine, pgInc, pgVec, dot3]
          constructor
          · intro h; exfalso; apply hb; linear_combination h
          · rintro ⟨none | t, ht⟩ <;> simp at ht
  · refine hbij (fun x => match x with
      | some t => Sum.inl (t, 0)
      | none => Sum.inr (Sum.inl 0)) ?_ ?_
    · rintro (none | t1) (none | t2) h
      · rfl
      · simp at h
      · simp at h
      · simp at h; rw [h]
    · intro p
      rcases p with ⟨x, y⟩ | y | ⟨⟩
      · simp only [mem_pgLine, pgInc, pgVec, dot3]
        constructor
        · intro h
          refine ⟨some x, ?_⟩
          simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
          linear_combination -h
        · rintro ⟨none | t, ht⟩
          · simp at ht
          · simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
            rcases ht with ⟨rfl, rfl⟩; ring
      · simp only [mem_pgLine, pgInc, pgVec, dot3]
        constructor
        · intro h
          refine ⟨none, ?_⟩
          simp only [Sum.inr.injEq, Sum.inl.injEq]
          linear_combination -h
        · rintro ⟨none | t, ht⟩
          · simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
            subst ht; ring
          · simp at ht
      · simp only [mem_pgLine, pgInc, pgVec, dot3]
        constructor
        · intro h; exfalso; exact one_ne_zero (by linear_combination h : (1 : F) = 0)
        · rintro ⟨none | t, ht⟩ <;> simp at ht

/-- Dually, every point lies on exactly `q + 1` lines. -/
lemma card_lines_through (p : PGPt F) :
    (Finset.univ.filter (fun l : PGPt F => p ∈ pgLine l)).card = Fintype.card F + 1 := by
  have heq : Finset.univ.filter (fun l : PGPt F => p ∈ pgLine l) = pgLine p := by
    ext l
    simp [pgLine, pgInc_comm]
  rw [heq, card_pgLine]

/-- Dually, any two distinct points lie on a unique common line. -/
lemma card_lines_through_pair {p₁ p₂ : PGPt F} (hne : p₁ ≠ p₂) :
    (Finset.univ.filter (fun l : PGPt F => p₁ ∈ pgLine l ∧ p₂ ∈ pgLine l)).card = 1 := by
  have heq : Finset.univ.filter (fun l : PGPt F => p₁ ∈ pgLine l ∧ p₂ ∈ pgLine l) =
      pgLine p₁ ∩ pgLine p₂ := by
    ext l
    simp [pgLine, pgInc_comm]
  rw [heq, card_pgLine_inter_ne hne]

end ProjectivePlaneFinite

section PG64

/-- Finite field of order `64 = 2^6`. -/
abbrev F64 : Type := GaloisField 2 6

instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance instFintypeF64 : Fintype F64 := Fintype.ofFinite F64

noncomputable instance instDecidableEqF64 : DecidableEq F64 := Classical.decEq F64

lemma card_F64 : Fintype.card F64 = 64 := by
  have h := GaloisField.card 2 6 (by norm_num : 6 ≠ 0)
  rw [Nat.card_eq_fintype_card] at h
  norm_num at h
  exact h

/-- Point / line type of `PG(2, 64)`. -/
abbrev Pt64 : Type := PGPt F64

lemma card_Pt64 : Fintype.card Pt64 = 4161 := by
  rw [card_pgPt F64, card_F64]

lemma card_pgLine64 (l : Pt64) : (pgLine l).card = 65 := by
  rw [card_pgLine, card_F64]

lemma card_lines_through64 (p : Pt64) :
    (Finset.univ.filter (fun l : Pt64 => p ∈ pgLine l)).card = 65 := by
  rw [card_lines_through, card_F64]

lemma card_pgLine64_inter_ne {l₁ l₂ : Pt64} (hne : l₁ ≠ l₂) :
    (pgLine l₁ ∩ pgLine l₂).card = 1 :=
  card_pgLine_inter_ne hne

lemma card_lines_through64_pair {p₁ p₂ : Pt64} (hne : p₁ ≠ p₂) :
    (Finset.univ.filter (fun l : Pt64 => p₁ ∈ pgLine l ∧ p₂ ∈ pgLine l)).card = 1 :=
  card_lines_through_pair hne

lemma odd_card_pgLine64_inter (l₁ l₂ : Pt64) :
    Odd (pgLine l₁ ∩ pgLine l₂).card := by
  by_cases h : l₁ = l₂
  · subst h
    rw [Finset.inter_self, card_pgLine64]
    exact ⟨32, by norm_num⟩
  · rw [card_pgLine64_inter_ne h]
    exact ⟨0, by norm_num⟩

/-- Noncomputable enumeration `Pt64 ≃ Fin 4161`. -/
noncomputable def pt64Equiv : Pt64 ≃ Fin 4161 :=
  Fintype.equivFinOfCardEq card_Pt64

end PG64

section FanoComplements

/-- The 7 Fano lines on `Fin 7` as cyclic translates `{i, i + 1, i + 3}`. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  {i, i + 1, i + 3}

/-- The 7 Fano complements `D_i = Fin 7 \ fanoLine i`, each of size 4. -/
def fanoComp (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ \ fanoLine i

lemma card_fanoComp (i : Fin 7) : (fanoComp i).card = 4 := by
  revert i; decide

lemma card_fanoComp_containing (e : Fin 7) :
    (Finset.univ.filter (fun i : Fin 7 => e ∈ fanoComp i)).card = 4 := by
  revert e; decide

lemma card_fanoComp_containing_pair {e₁ e₂ : Fin 7} (hne : e₁ ≠ e₂) :
    (Finset.univ.filter (fun i : Fin 7 => e₁ ∈ fanoComp i ∧ e₂ ∈ fanoComp i)).card = 2 := by
  revert e₁ e₂ hne; decide

lemma card_fanoComp_inter_ne {i j : Fin 7} (hne : i ≠ j) :
    (fanoComp i ∩ fanoComp j).card = 2 := by
  revert i j hne; decide

lemma even_card_fanoComp_inter (i j : Fin 7) :
    Even (fanoComp i ∩ fanoComp j).card := by
  revert i j; decide

lemma even_card_fanoComp (i : Fin 7) :
    Even (fanoComp i).card := by
  revert i; decide

end FanoComplements

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design
