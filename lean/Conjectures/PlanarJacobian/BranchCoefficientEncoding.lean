import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

noncomputable section
namespace PlanarBranchEncoding
open MvPolynomial
private abbrev Plane := ℚ × ℚ
private def pt (w : ℤ × ℕ) : Plane := (w.1, w.2)
private def loc (e : Fin 2 →₀ ℕ) : Plane := (e 0, e 1)
private def expn (p : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2
private def polygon (vs : List (ℤ × ℕ)) := convexHull ℚ (pt '' {v | v ∈ vs})
private def poly {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) :=
  convexHull ℚ (loc '' (P.support : Set _))
private def enc {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) (a b : ℕ)
    (vs : List (ℤ × ℕ)) :=
  (∀ e ∈ P.support, e 0 ≤ a ∧ e 1 ≤ b ∧ loc e ∈ polygon vs) ∧
  (∀ w ∈ vs, P.coeff (expn (w.1.toNat, w.2)) ≠ 0)

private def dot (a b : ℚ) : Plane →ₗ[ℚ] ℚ :=
  a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ

private theorem peak_convex (f : Plane →ₗ[ℚ] ℚ) (w : Plane) :
    Convex ℚ {z | z = w ∨ f z < f w} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  change a • x + b • y = w ∨ f (a • x + b • y) < f w
  change x = w ∨ f x < f w at hx
  change y = w ∨ f y < f w at hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    simp [← add_smul, hab]
  all_goals right
  all_goals simp only [map_add, map_smul, smul_eq_mul]
  · nlinarith [mul_lt_mul_of_pos_left hy hb, congrArg (· * f x) hab]
  · nlinarith [mul_lt_mul_of_pos_left hx ha, congrArg (· * f y) hab]
  · nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb,
      congrArg (· * f w) hab]

private theorem coords (e : Fin 2 →₀ ℕ) : expn (e 0, e 1) = e := by
  ext i
  fin_cases i <;> simp [expn]

private theorem encoding {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k)
    (a b : ℕ) (vs : List (ℤ × ℕ))
    (bounds : ∀ w ∈ vs, 0 ≤ w.1 ∧ w.1 ≤ (a : ℤ) ∧ w.2 ≤ b)
    (peaks : ∀ w ∈ vs, ∃ c d : ℚ, ∀ z ∈ vs, z = w ∨ dot c d (pt z) < dot c d (pt w)) :
    poly P = polygon vs ↔ enc P a b vs := by
  classical
  constructor
  · intro heq
    have hs (e) (he : e ∈ P.support) : loc e ∈ polygon vs :=
      heq ▸ subset_convexHull ℚ _ ⟨e, he, rfl⟩
    constructor
    · intro e he
      have hx : polygon vs ⊆ {z : Plane | z.1 ≤ (a : ℚ)} :=
        convexHull_min (by rintro _ ⟨w, hw, rfl⟩; change (w.1 : ℚ) ≤ a; exact_mod_cast (bounds w hw).2.1)
          (convex_halfSpace_le (LinearMap.fst ℚ ℚ ℚ).isLinear _)
      have hy : polygon vs ⊆ {z : Plane | z.2 ≤ (b : ℚ)} :=
        convexHull_min (by rintro _ ⟨w, hw, rfl⟩; change (w.2 : ℚ) ≤ b; exact_mod_cast (bounds w hw).2.2)
          (convex_halfSpace_le (LinearMap.snd ℚ ℚ ℚ).isLinear _)
      refine ⟨?_, ?_, hs e he⟩
      · exact_mod_cast (show ((e 0 : ℕ) : ℚ) ≤ a from hx (hs e he))
      · exact_mod_cast (show ((e 1 : ℕ) : ℚ) ≤ b from hy (hs e he))
    · intro w hw
      obtain ⟨c,d,hp⟩ := peaks w hw
      let f := dot c d
      have hh : polygon vs ⊆ {z | z = pt w ∨ f z < f (pt w)} :=
        convexHull_min (by
          rintro _ ⟨z,hz,rfl⟩
          exact (hp z hz).imp (congrArg pt) id) (peak_convex f (pt w))
      by_contra hzero
      have strict : poly P ⊆ {z | f z < f (pt w)} := by
        apply convexHull_min _ (convex_halfSpace_lt f.isLinear _)
        rintro _ ⟨e,he,rfl⟩
        rcases hh (hs e he) with h | h
        · have h0 : (e 0 : ℤ) = w.1 := by exact_mod_cast (show ((e 0 : ℕ) : ℚ) = (w.1 : ℚ) from congrArg Prod.fst h)
          have h1 : e 1 = w.2 := by exact_mod_cast (show ((e 1 : ℕ) : ℚ) = (w.2 : ℚ) from congrArg Prod.snd h)
          have h0' := congrArg Int.toNat h0
          simp only [Int.toNat_natCast] at h0'
          rw [← h0', ← h1, coords] at hzero
          exact False.elim ((MvPolynomial.mem_support_iff.mp he) hzero)
        · exact h
      have hw' : pt w ∈ poly P := heq.symm ▸ subset_convexHull ℚ _ ⟨w,hw,rfl⟩
      exact lt_irrefl (f (pt w)) (strict hw')
  · rintro ⟨hs,hv⟩
    apply Set.Subset.antisymm
    · exact convexHull_min (by rintro _ ⟨e,he,rfl⟩; exact (hs e he).2.2) (convex_convexHull ..)
    · apply convexHull_min _ (convex_convexHull ..)
      rintro _ ⟨w,hw,rfl⟩
      apply subset_convexHull
      refine ⟨_, MvPolynomial.mem_support_iff.mpr (hv w hw), ?_⟩
      ext <;> simp [loc, expn, pt]
      exact_mod_cast Int.toNat_of_nonneg (bounds w hw).1

private theorem deriv_bound {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k)
    (i j : Fin 2) (n : ℕ) (h : F.degreeOf j ≤ n) :
    (pderiv i F).degreeOf j ≤ n - (if i = j then 1 else 0) := by
  classical
  apply degreeOf_le_iff.mpr
  intro e he
  have hc := mem_support_iff.mp he
  rw [coeff_pderiv] at hc
  have hm := (degreeOf_le_iff.mp h) _ (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  by_cases hij : i = j
  · subst i
    simp at hm ⊢
    omega
  · simpa [Finsupp.single_apply, hij, Ne.symm hij] using hm

private theorem window {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k)
    (p0 : P.degreeOf 0 ≤ 8) (p1 : P.degreeOf 1 ≤ 16)
    (q0 : Q.degreeOf 0 ≤ 12) (q1 : Q.degreeOf 1 ≤ 24) :
    let J := pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
    let D := J - X 0 ^ 2
    (∀ (i : Fin 20) (j : Fin 40), D.coeff (expn (i.val, j.val)) = 0) →
      J = X 0 ^ 2 := by
  classical
  intro J D hz
  have bd (i : Fin 2) (a b : ℕ) (ha : P.degreeOf i ≤ a) (hb : Q.degreeOf i ≤ b)
      (ha' : 0 < a) (hb' : 0 < b) (hm : 2 < a+b) : D.degreeOf i < a+b := by
    have h₁ := deriv_bound P 0 i a ha
    have h₂ := deriv_bound Q 1 i b hb
    have h₃ := deriv_bound P 1 i a ha
    have h₄ := deriv_bound Q 0 i b hb
    have h₅ := degreeOf_mul_le i (pderiv 0 P) (pderiv 1 Q)
    have h₆ := degreeOf_mul_le i (pderiv 1 P) (pderiv 0 Q)
    have h₇ := degreeOf_sub_le i (pderiv 0 P * pderiv 1 Q) (pderiv 1 P * pderiv 0 Q)
    have h₈ := degreeOf_sub_le i J ((X 0 : MvPolynomial (Fin 2) k) ^ 2)
    change D.degreeOf i ≤ max (J.degreeOf i) _ at h₈
    change J.degreeOf i ≤ _ at h₇
    have hx : ((X 0 : MvPolynomial (Fin 2) k) ^ 2).degreeOf i ≤ 2 := by
      fin_cases i
      · simp
      · rw [degreeOf_X_pow_of_ne _ (by decide)]
        decide
    apply lt_of_le_of_lt h₈
    apply max_lt (lt_of_le_of_lt h₇ ?_) (lt_of_le_of_lt hx hm)
    apply max_lt (lt_of_le_of_lt h₅ ?_) (lt_of_le_of_lt h₆ ?_)
    all_goals rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
    all_goals norm_num at h₁ h₂ h₃ h₄
    all_goals omega
  have hx := bd 0 8 12 p0 q0 (by decide) (by decide) (by decide)
  have hy := bd 1 16 24 p1 q1 (by decide) (by decide) (by decide)
  apply sub_eq_zero.mp
  change D = 0
  ext e
  change D.coeff e = 0
  by_contra h
  have he := mem_support_iff.mpr h
  have hi := le_degreeOf_of_mem_support 0 he
  have hj := le_degreeOf_of_mem_support 1 he
  exact h (by simpa only [coords] using hz ⟨e 0, by omega⟩ ⟨e 1, by omega⟩)

private def verticesp (b : Bool) : List (ℤ × ℕ) :=
  if b then [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)] else [(0, 0), (1, 0), (8, 14), (8, 16)]

private theorem enc_p {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) (b : Bool) :
    poly P = polygon (verticesp b) ↔ enc P 8 16 (verticesp b) := by
  apply encoding
  · cases b <;> decide
  · have cert : ∀ w ∈ verticesp true, ∃ c d : ℚ, ∀ z ∈ verticesp true,
        z = w ∨ dot c d (pt z) < dot c d (pt w) := by
      intro w hw
      simp only [verticesp, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨-1, -1, by norm_num [verticesp, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨1, -1, by norm_num [verticesp, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨3, -1, by norm_num [verticesp, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨0, 1, by norm_num [verticesp, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨-2, 1, by norm_num [verticesp, List.forall_mem_cons, dot, pt]⟩
    have sub : ∀ z ∈ verticesp b, z ∈ verticesp true := by cases b <;> decide
    intro w hw
    obtain ⟨c,d,h⟩ := cert w (sub w hw)
    exact ⟨c,d,fun z hz => h z (sub z hz)⟩

private def verticesq (b : Bool) : List (ℤ × ℕ) :=
  if b then [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)] else [(0, 0), (2, 1), (12, 21), (12, 24)]

private theorem enc_q {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) (b : Bool) :
    poly P = polygon (verticesq b) ↔ enc P 12 24 (verticesq b) := by
  apply encoding
  · cases b <;> decide
  · have cert : ∀ w ∈ verticesq true, ∃ c d : ℚ, ∀ z ∈ verticesq true,
        z = w ∨ dot c d (pt z) < dot c d (pt w) := by
      intro w hw
      simp only [verticesq, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, -1, by norm_num [verticesq, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨1, -1, by norm_num [verticesq, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨3, -1, by norm_num [verticesq, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨0, 1, by norm_num [verticesq, List.forall_mem_cons, dot, pt]⟩
      · exact ⟨-2, 1, by norm_num [verticesq, List.forall_mem_cons, dot, pt]⟩
    have sub : ∀ z ∈ verticesq b, z ∈ verticesq true := by cases b <;> decide
    intro w hw
    obtain ⟨c,d,h⟩ := cert w (sub w hw)
    exact ⟨c,d,fun z hz => h z (sub z hz)⟩

end PlanarBranchEncoding

open PlanarBranchEncoding MvPolynomial

theorem Conjectures.PlanarJacobian.BranchCoefficientEncoding : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
      Finsupp.single 0 e.1 + Finsupp.single 1 e.2
    let hull : List (ℤ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
      convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ vertices})
    let N : A → Set (ℚ × ℚ) := fun P =>
      convexHull ℚ ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℚ), (e 1 : ℚ))) '' (P.support : Set _))
    ∀ (b : Bool) (P Q : A),
    let Vp : List (ℤ × ℕ) := if b then [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)] else [(0, 0), (1, 0), (8, 14), (8, 16)]
    let Vq : List (ℤ × ℕ) := if b then [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)] else [(0, 0), (2, 1), (12, 21), (12, 24)]
    let Enc : A → ℕ → ℕ → List (ℤ × ℕ) → Prop := fun F a c vv =>
      (∀ e ∈ F.support, e 0 ≤ a ∧ e 1 ≤ c ∧
        ((e 0 : ℚ), (e 1 : ℚ)) ∈ hull vv) ∧
      (∀ v ∈ vv, F.coeff (eOf (v.1.toNat, v.2)) ≠ 0)
    let D := J P Q - X 0 ^ 2
    (N P = hull Vp ∧ N Q = hull Vq ∧ J P Q = X 0 ^ 2) ↔
      Enc P 8 16 Vp ∧ Enc Q 12 24 Vq ∧
        ∀ (i : Fin 20) (j : Fin 40),
          D.coeff (eOf (i.val, j.val)) = 0) := by
  classical
  intro k _ _ A X J eOf hull N b P Q Vp Vq Enc D
  have hp := enc_p P b
  have hq := enc_q Q b
  constructor
  · rintro ⟨p, q, h⟩
    refine ⟨hp.mp p, hq.mp q, ?_⟩
    intro i j
    dsimp only [D]
    simp [h]
  · rintro ⟨p, q, h⟩
    refine ⟨hp.mpr p, hq.mpr q, ?_⟩
    apply window P Q _ _ _ _ h
    · exact degreeOf_le_iff.mpr fun e he => (p.1 e he).1
    · exact degreeOf_le_iff.mpr fun e he => (p.1 e he).2.1
    · exact degreeOf_le_iff.mpr fun e he => (q.1 e he).1
    · exact degreeOf_le_iff.mpr fun e he => (q.1 e he).2.1

