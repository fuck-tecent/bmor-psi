import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

open MvPolynomial Polynomial Finset BigOperators

noncomputable section

abbrev Poly3 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K
abbrev Poly2 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev Pt3 (K : Type*) := K × K × K

/-- Evaluate a 3-variable polynomial at a point `(x, y, z)`. -/
def eval3 {K : Type*} [CommRing K] (f : Poly3 K) (p : Pt3 K) : K :=
  MvPolynomial.eval ![p.1, p.2.1, p.2.2] f

lemma eval3_add {K : Type*} [CommRing K] (f g : Poly3 K) (p : Pt3 K) :
    eval3 (f + g) p = eval3 f p + eval3 g p := by
  simp [eval3]

lemma eval3_mul {K : Type*} [CommRing K] (f g : Poly3 K) (p : Pt3 K) :
    eval3 (f * g) p = eval3 f p * eval3 g p := by
  simp [eval3]

lemma eval3_sub {K : Type*} [CommRing K] (f g : Poly3 K) (p : Pt3 K) :
    eval3 (f - g) p = eval3 f p - eval3 g p := by
  simp [eval3]

lemma eval3_C {K : Type*} [CommRing K] (c : K) (p : Pt3 K) :
    eval3 (MvPolynomial.C c) p = c := by
  simp [eval3]

lemma eval3_X0 {K : Type*} [CommRing K] (p : Pt3 K) :
    eval3 (MvPolynomial.X 0) p = p.1 := by
  simp [eval3]

lemma eval3_X1 {K : Type*} [CommRing K] (p : Pt3 K) :
    eval3 (MvPolynomial.X 1) p = p.2.1 := by
  simp [eval3]

lemma eval3_X2 {K : Type*} [CommRing K] (p : Pt3 K) :
    eval3 (MvPolynomial.X 2) p = p.2.2 := by
  simp [eval3]

/-- A nonzero univariate polynomial over an infinite integral domain has a non-root. -/
lemma exists_eval_ne_zero_poly {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {f : K[X]} (hf : f ≠ 0) : ∃ x : K, f.eval x ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set K) ⊆ (f.roots.toFinset : Set K) := by
    intro x _
    simp [Polynomial.mem_roots hf, h x]
  have hfin : (Set.univ : Set K).Finite := (Finset.finite_toSet _).subset hsub
  exact Set.infinite_univ hfin

/-- A nonzero multivariate polynomial over an infinite integral domain has a non-root. -/
lemma exists_eval_ne_zero_mv {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {n : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ x : Fin n → K, MvPolynomial.eval x f ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have h0 : f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := by
      have h := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm_apply_apply f
      have hev : MvPolynomial.eval Fin.elim0 f = (MvPolynomial.isEmptyRingEquiv K (Fin 0)) f := by
        rw [MvPolynomial.isEmptyRingEquiv_apply, MvPolynomial.eval_eq']
        have hsupp : f.support ⊆ {0} := by
          intro s _; simp [Subsingleton.elim s 0]
        rw [Finset.sum_subset hsupp (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])]
        simp
      rw [hev]
      simpa using h.symm
    intro hzero
    apply hf
    rw [h0, hzero, map_zero]
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv K n
    have hne : e f ≠ 0 := fun h => hf (e.injective (by simpa using h))
    have hlead : (e f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    obtain ⟨x', hx'⟩ := ih hlead
    let p : K[X] := (e f).map (MvPolynomial.eval x')
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hcoeff : p.coeff (e f).natDegree = 0 := by rw [hp0]; simp
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hx' hcoeff
    obtain ⟨t, ht⟩ := exists_eval_ne_zero_poly hp_ne
    refine ⟨Fin.cons t x', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons t x') f = p.eval t := by
      simpa [p, e] using MvPolynomial.eval_eq_eval_mv_eval' x' t f
    rw [heval]
    exact ht

/-- A finite collection of nonzero multivariate polynomials over an infinite field
admits a common non-root. -/
lemma exists_eval_forall_ne_zero_mv {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {n : ℕ} (S : Finset (MvPolynomial (Fin n) K)) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ x : Fin n → K, ∀ f ∈ S, MvPolynomial.eval x f ≠ 0 := by
  classical
  have hprod : (∏ f ∈ S, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_mv hprod
  refine ⟨x, fun f hf h0 => hx ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hf h0

/-- An affine line in `K^3` specified by basepoint `p0` and nonzero direction `v`. -/
structure Line3 (K : Type*) [CommRing K] where
  p0 : Pt3 K
  v : Pt3 K
  v_ne : v ≠ (0, 0, 0)

namespace Line3

variable {K : Type*} [CommRing K]

/-- Point at parameter `t` on line `L`. -/
def point (L : Line3 K) (t : K) : Pt3 K :=
  (L.p0.1 + t * L.v.1, L.p0.2.1 + t * L.v.2.1, L.p0.2.2 + t * L.v.2.2)

/-- Set of points on line `L`. -/
def pts (L : Line3 K) : Set (Pt3 K) :=
  {q | ∃ t : K, L.point t = q}

/-- Restriction of a 3-variable polynomial `f` to line `L`, as a univariate polynomial in `K[X]`. -/
def restrict (L : Line3 K) (f : Poly3 K) : K[X] :=
  MvPolynomial.aeval
    ![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
      Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
      Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] f

lemma eval_restrict (L : Line3 K) (f : Poly3 K) (t : K) :
    (L.restrict f).eval t = eval3 f (L.point t) := by
  unfold restrict eval3 point
  have h : (Polynomial.aeval t).comp (MvPolynomial.aeval
      ![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
        Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
        Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X]) =
      MvPolynomial.aeval ![L.p0.1 + t * L.v.1, L.p0.2.1 + t * L.v.2.1, L.p0.2.2 + t * L.v.2.2] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> (simp; ring)
  have h1 := AlgHom.congr_fun h f
  rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h1
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h1

lemma restrict_add (L : Line3 K) (f g : Poly3 K) :
    L.restrict (f + g) = L.restrict f + L.restrict g :=
  map_add _ f g

lemma restrict_mul (L : Line3 K) (f g : Poly3 K) :
    L.restrict (f * g) = L.restrict f * L.restrict g :=
  map_mul _ f g

lemma restrict_smul (L : Line3 K) (c : K) (f : Poly3 K) :
    L.restrict (c • f) = c • L.restrict f :=
  map_smul _ c f

lemma natDegree_restrict_le (L : Line3 K) (f : Poly3 K) :
    (L.restrict f).natDegree ≤ f.totalDegree := by
  unfold restrict
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have hdeg_var : ∀ i : Fin 3,
      ((![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
          Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
          Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] i : K[X]) ^ (s i)).natDegree ≤
        s i := by
    intro i
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1 : (![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
          Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
          Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] i : K[X]).natDegree ≤ 1 := by
      fin_cases i <;>
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_mul_le).trans
            (by simpa using Polynomial.natDegree_X_le (R := K))))
    calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ h1
      _ = s i := mul_one _
  calc
    ((algebraMap K K[X]) (f.coeff s) * ∏ i : Fin 3,
        (![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
           Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
           Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] i) ^ (s i)).natDegree
        ≤ ((algebraMap K K[X]) (f.coeff s)).natDegree +
          (∏ i : Fin 3,
            (![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
               Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
               Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] i) ^ (s i)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin 3,
          ((![Polynomial.C L.p0.1 + Polynomial.C L.v.1 * Polynomial.X,
              Polynomial.C L.p0.2.1 + Polynomial.C L.v.2.1 * Polynomial.X,
              Polynomial.C L.p0.2.2 + Polynomial.C L.v.2.2 * Polynomial.X] i) ^ (s i)).natDegree := by
          rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
    _ ≤ ∑ i : Fin 3, s i := by
          rw [zero_add]
          exact Finset.sum_le_sum fun i _ => hdeg_var i
    _ ≤ f.totalDegree := by
          have h := MvPolynomial.le_totalDegree hs
          simpa [Finsupp.sum_fintype] using h

lemma point_injective {K : Type*} [CommRing K] [IsDomain K] (L : Line3 K) :
    Function.Injective L.point := by
  intro t₁ t₂ h
  have h1 : L.p0.1 + t₁ * L.v.1 = L.p0.1 + t₂ * L.v.1 := congrArg Prod.fst h
  have h2 : L.p0.2.1 + t₁ * L.v.2.1 = L.p0.2.1 + t₂ * L.v.2.1 := congrArg (fun x => x.2.1) h
  have h3 : L.p0.2.2 + t₁ * L.v.2.2 = L.p0.2.2 + t₂ * L.v.2.2 := congrArg (fun x => x.2.2) h
  by_cases hv1 : L.v.1 ≠ 0
  · exact mul_right_cancel₀ hv1 (add_left_cancel h1)
  · by_cases hv2 : L.v.2.1 ≠ 0
    · exact mul_right_cancel₀ hv2 (add_left_cancel h2)
    · have hv3 : L.v.2.2 ≠ 0 := by
        intro hv3
        apply L.v_ne
        push Not at hv1 hv2
        ext <;> assumption
      exact mul_right_cancel₀ hv3 (add_left_cancel h3)

/-- If `f` vanishes at more than `f.totalDegree` distinct points of `L`, then `L.restrict f = 0`. -/
lemma restrict_eq_zero_of_card_roots_gt {K : Type*} [CommRing K] [IsDomain K]
    (L : Line3 K) (f : Poly3 K) (T : Finset K)
    (hT : f.totalDegree < T.card) (hvan : ∀ t ∈ T, eval3 f (L.point t) = 0) :
    L.restrict f = 0 := by
  classical
  by_contra hne
  have hsub : T ⊆ (L.restrict f).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_restrict]
    exact hvan t ht
  have hcard : T.card ≤ (L.restrict f).natDegree := by
    calc
      T.card ≤ (L.restrict f).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (L.restrict f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (L.restrict f).natDegree := Polynomial.card_roots' _
  have hdeg := L.natDegree_restrict_le f
  omega

/-- If `L.restrict f ≠ 0`, then at most `f.totalDegree` points on `L` are zeros of `f`. -/
lemma card_zeros_on_line_le {K : Type*} [CommRing K] [IsDomain K]
    (L : Line3 K) (f : Poly3 K) (hne : L.restrict f ≠ 0) (T : Finset K)
    (hvan : ∀ t ∈ T, eval3 f (L.point t) = 0) :
    T.card ≤ f.totalDegree := by
  by_contra hgt
  push Not at hgt
  exact hne (restrict_eq_zero_of_card_roots_gt L f T hgt hvan)

/-- Over an infinite domain, `L.restrict f = 0` iff `f` vanishes at every point of `L`. -/
lemma restrict_eq_zero_iff_forall {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (L : Line3 K) (f : Poly3 K) :
    L.restrict f = 0 ↔ ∀ t : K, eval3 f (L.point t) = 0 := by
  constructor
  · intro h t
    rw [← eval_restrict, h, Polynomial.eval_zero]
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := exists_eval_ne_zero_poly hne
    rw [eval_restrict] at ht
    exact ht (h t)

end Line3

/-- Basis exponent set for degree `≤ d`: triples `(a, b, c)` with `a + b + c ≤ d`. -/
def expsLe (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (d + 1) ×ˢ (Finset.range (d + 1) ×ˢ Finset.range (d + 1))).filter
    (fun z => z.1 + z.2.1 + z.2.2 ≤ d)).image
    (fun z => Finsupp.equivFunOnFinite.symm ![z.1, z.2.1, z.2.2])

lemma card_expsLe (d : ℕ) : (expsLe d).card = (d + 3).choose 3 := by
  have hinj : Set.InjOn (fun z : ℕ × ℕ × ℕ =>
      Finsupp.equivFunOnFinite.symm ![z.1, z.2.1, z.2.2])
      ↑((Finset.range (d + 1) ×ˢ (Finset.range (d + 1) ×ˢ Finset.range (d + 1))).filter
        (fun z => z.1 + z.2.1 + z.2.2 ≤ d)) := by
    rintro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    subst h0; subst h1; subst h2; rfl
  rw [expsLe, Finset.card_image_of_injOn hinj]
  clear hinj
  induction d with
  | zero => decide
  | succ d ih =>
    have hsplit : ((Finset.range (d + 2) ×ˢ (Finset.range (d + 2) ×ˢ Finset.range (d + 2))).filter
        (fun z => z.1 + z.2.1 + z.2.2 ≤ d + 1)) =
      ((Finset.range (d + 1) ×ˢ (Finset.range (d + 1) ×ˢ Finset.range (d + 1))).filter
        (fun z => z.1 + z.2.1 + z.2.2 ≤ d)) ∪
      ((Finset.range (d + 2) ×ˢ Finset.range (d + 2)).filter (fun z => z.1 + z.2 ≤ d + 1)).image
        (fun z => (z.1, z.2, d + 1 - z.1 - z.2)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, hsum⟩
        by_cases hle : a + b + c ≤ d
        · left
          exact ⟨⟨by omega, by omega, by omega⟩, hle⟩
        · right
          refine ⟨(a, b), ⟨⟨ha, hb⟩, by omega⟩, ?_⟩
          ext <;> dsimp; omega
      · rintro (⟨⟨ha, hb, hc⟩, hsum⟩ | ⟨⟨a', b'⟩, ⟨⟨ha', hb'⟩, hsum'⟩, heq⟩)
        · exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
        · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact ⟨⟨ha', hb', by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.range (d + 1) ×ˢ (Finset.range (d + 1) ×ˢ Finset.range (d + 1))).filter
          (fun z => z.1 + z.2.1 + z.2.2 ≤ d))
        (((Finset.range (d + 2) ×ˢ Finset.range (d + 2)).filter (fun z => z.1 + z.2 ≤ d + 1)).image
          (fun z => (z.1, z.2, d + 1 - z.1 - z.2))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_image] at hz1 hz2
      rcases hz2 with ⟨⟨a', b'⟩, ⟨_, hsum'⟩, rfl⟩
      dsimp at hz1
      omega
    have hinj2 : Set.InjOn (fun z : ℕ × ℕ => (z.1, z.2, d + 1 - z.1 - z.2))
        ↑((Finset.range (d + 2) ×ˢ Finset.range (d + 2)).filter (fun z => z.1 + z.2 ≤ d + 1)) := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, _⟩
      rfl
    have hcard2 : ∀ n : ℕ,
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun z => z.1 + z.2 ≤ n)).card =
          (n + 2).choose 2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ihn =>
        have hs : (Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun z => z.1 + z.2 ≤ n + 1) =
            (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun z => z.1 + z.2 ≤ n) ∪
            (Finset.range (n + 2)).image (fun a => (a, n + 1 - a)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hsum⟩
            by_cases hle : a + b ≤ n
            · left; exact ⟨⟨by omega, by omega⟩, hle⟩
            · right; exact ⟨a, ha, by ext <;> dsimp; omega⟩
          · rintro (⟨⟨ha, hb⟩, hsum⟩ | ⟨a', ha', heq⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨⟨ha', by omega⟩, by omega⟩
        have hd2 : Disjoint
            ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun z => z.1 + z.2 ≤ n))
            ((Finset.range (n + 2)).image (fun a => (a, n + 1 - a))) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hz1 hz2
          rcases hz2 with ⟨a', ha', rfl⟩
          dsimp at hz1
          omega
        have hi2 : Set.InjOn (fun a : ℕ => (a, n + 1 - a)) ↑(Finset.range (n + 2)) := by
          intro a₁ _ a₂ _ heq
          exact congrArg Prod.fst heq
        rw [hs, Finset.card_union_of_disjoint hd2, ihn, Finset.card_image_of_injOn hi2,
          Finset.card_range]
        have hch : (n + 1 + 2).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 := by
          simpa [Nat.add_assoc] using Nat.choose_succ_succ (n + 2) 1
        simp only [Nat.choose_one_right] at hch
        omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj2,
      hcard2 (d + 1)]
    have hch : (d + 1 + 3).choose 3 = (d + 3).choose 2 + (d + 3).choose 3 := by
      simpa [Nat.add_assoc] using Nat.choose_succ_succ (d + 3) 2
    have h2 : d + 1 + 2 = d + 3 := by omega
    rw [h2]
    omega

/-- Interpolation: if `Lset.card * (d + 1) < (d + 3).choose 3`, there exists a nonzero polynomial
`Q : Poly3 K` of total degree `≤ d` vanishing on every line in `Lset`. -/
theorem exists_poly_vanishing_on_lines {K : Type*} [Field K]
    (Lset : Finset (Line3 K)) (d : ℕ)
    (hdim : Lset.card * (d + 1) < (d + 3).choose 3) :
    ∃ Q : Poly3 K, Q ≠ 0 ∧ Q.totalDegree ≤ d ∧ ∀ L ∈ Lset, L.restrict Q = 0 := by
  classical
  let V := expsLe d → K
  let W := Lset → Fin (d + 1) → K
  let toPoly : V →ₗ[K] Poly3 K :=
    { toFun := fun c => ∑ s : expsLe d, MvPolynomial.monomial s.1 (c s)
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.add_apply, map_add]
      map_smul' := fun a c => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.smul_apply, MvPolynomial.smul_monomial] }
  have htoPoly_inj : Function.Injective toPoly := by
    intro c₁ c₂ heq
    funext s
    have hcoeff := congrArg (fun p : Poly3 K => p.coeff s.1) heq
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hcoeff
    simpa using hcoeff
  have htoPoly_deg : ∀ c : V, (toPoly c).totalDegree ≤ d := by
    intro c
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    apply Finset.sup_le
    intro s _
    by_cases h0 : c s = 0
    · simp [h0]
    · rw [MvPolynomial.totalDegree_monomial _ h0]
      rcases Finset.mem_image.mp s.2 with ⟨⟨a, b, e⟩, hmem, hEq⟩
      have hsum : a + b + e ≤ d := (Finset.mem_filter.mp hmem).2
      rw [← hEq]
      have hval : ((Finsupp.equivFunOnFinite.symm ![a, b, e] : Fin 3 →₀ ℕ).sum fun _ n => n) =
          a + b + e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
        rfl
      rw [hval]
      exact hsum
  let evalMap : V →ₗ[K] W :=
    { toFun := fun c L j => (L.1.restrict (toPoly c)).coeff j.1
      map_add' := fun c₁ c₂ => by
        funext L j
        change (L.1.restrict (toPoly (c₁ + c₂))).coeff j.1 =
          (L.1.restrict (toPoly c₁)).coeff j.1 + (L.1.restrict (toPoly c₂)).coeff j.1
        rw [map_add, Line3.restrict_add, Polynomial.coeff_add]
      map_smul' := fun a c => by
        funext L j
        change (L.1.restrict (toPoly (a • c))).coeff j.1 =
          a * (L.1.restrict (toPoly c)).coeff j.1
        rw [map_smul, Line3.restrict_smul]
        simp [smul_eq_mul] }
  have hfinV : Module.finrank K V = (d + 3).choose 3 := by
    rw [Module.finrank_pi, Fintype.card_coe, card_expsLe]
  have hfinW : Module.finrank K W = Lset.card * (d + 1) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
  have hlt : Module.finrank K W < Module.finrank K V := by
    rw [hfinV, hfinW]; exact hdim
  have hker_pos : 0 < Module.finrank K (LinearMap.ker evalMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
    have hrg : Module.finrank K (LinearMap.range evalMap) ≤ Module.finrank K W :=
      Submodule.finrank_le _
    omega
  have hnt : Nontrivial (LinearMap.ker evalMap) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨c, hc⟩, hcne⟩ := exists_ne (0 : LinearMap.ker evalMap)
  have hc0 : c ≠ 0 := fun h => hcne (Subtype.ext h)
  refine ⟨toPoly c, fun h0 => hc0 (htoPoly_inj (h0.trans (map_zero toPoly).symm)),
    htoPoly_deg c, ?_⟩
  intro L hL
  ext n
  by_cases hn : n < d + 1
  · have hval : evalMap c ⟨L, hL⟩ ⟨n, hn⟩ = 0 := by
      have h0 : evalMap c = 0 := hc
      exact congrFun (congrFun h0 ⟨L, hL⟩) ⟨n, hn⟩
    simpa [evalMap] using hval
  · have hdeg : (L.restrict (toPoly c)).natDegree ≤ d :=
      (L.natDegree_restrict_le _).trans (htoPoly_deg c)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Any 3 lines in `K^3` lie in the zero set of a nonzero polynomial of degree `≤ 2`. -/
theorem exists_quadric_through_three_lines {K : Type*} [Field K]
    (L1 L2 L3 : Line3 K) :
    ∃ g : Poly3 K, g ≠ 0 ∧ g.totalDegree ≤ 2 ∧
      L1.restrict g = 0 ∧ L2.restrict g = 0 ∧ L3.restrict g = 0 := by
  classical
  let S : Finset (Line3 K) := {L1, L2, L3}
  have hcard : S.card ≤ 3 := by
    have h1 : S.card ≤ ({L2, L3} : Finset _).card + 1 := Finset.card_insert_le L1 {L2, L3}
    have h2 : ({L2, L3} : Finset _).card ≤ ({L3} : Finset _).card + 1 := Finset.card_insert_le L2 {L3}
    have h3 : ({L3} : Finset _).card = 1 := Finset.card_singleton L3
    omega
  have hdim : S.card * (2 + 1) < (2 + 3).choose 3 := by
    have h10 : (2 + 3).choose 3 = 10 := by decide
    omega
  obtain ⟨g, hgnz, hgdeg, hgvan⟩ := exists_poly_vanishing_on_lines S 2 hdim
  exact ⟨g, hgnz, hgdeg,
    hgvan L1 (by simp [S]), hgvan L2 (by simp [S]), hgvan L3 (by simp [S])⟩

/-- An invertible linear substitution in `Poly3 K` given by a shear `(x, y, z) ↦ (x + a*y, y, z + b*y)`
to make a nonzero polynomial of total degree `d` have `natDegree` in variable `1` equal to `d`
with nonzero constant leading coefficient in `K`. -/
def shearY {K : Type*} [CommRing K] (a b : K) : Poly3 K →ₐ[K] Poly3 K :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1,
      MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1]

def shearYEquiv {K : Type*} [CommRing K] (a b : K) : Poly3 K ≃ₐ[K] Poly3 K :=
  AlgEquiv.ofAlgHom (shearY a b) (shearY (-a) (-b))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearY, add_assoc])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearY, add_assoc])

lemma eval3_shearY {K : Type*} [CommRing K] (a b : K) (f : Poly3 K) (p : Pt3 K) :
    eval3 (shearY a b f) p = eval3 f (p.1 + a * p.2.1, p.2.1, p.2.2 + b * p.2.1) := by
  unfold eval3 shearY
  have h1 : (MvPolynomial.aeval ![p.1, p.2.1, p.2.2]).comp
      (MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1,
          MvPolynomial.X 1,
          MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1]) =
      MvPolynomial.aeval ![p.1 + a * p.2.1, p.2.1, p.2.2 + b * p.2.1] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h2 := AlgHom.congr_fun h1 f
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h2

lemma totalDegree_shearY_le {K : Type*} [Field K] (a b : K) (f : Poly3 K) :
    (shearY a b f).totalDegree ≤ f.totalDegree := by
  unfold shearY
  set v : Fin 3 → Poly3 K :=
    ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1,
      MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have h1 : ∀ i : Fin 3, (v i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · change (MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1 : Poly3 K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X (0 : Fin 3)).le
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · change (MvPolynomial.X 1 : Poly3 K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_X (1 : Fin 3)).le
    · change (MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1 : Poly3 K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X (2 : Fin 3)).le
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hdeg_var : ∀ i : Fin 3, ((v i) ^ (s i)).totalDegree ≤ s i := by
    intro i
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc s i * (v i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (h1 i)
      _ = s i := mul_one _
  have hprod_eq : (∏ i : Fin 3, (v i) ^ (s i)) = ∏ i ∈ Finset.univ, (v i) ^ (s i) := rfl
  have hprod_deg : (∏ i : Fin 3, (v i) ^ (s i)).totalDegree ≤ ∑ i : Fin 3, s i := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ (fun i => (v i) ^ (s i))).trans ?_
    exact Finset.sum_le_sum fun i _ => hdeg_var i
  have hsum_eq : (∑ i : Fin 3, s i) = s.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ((algebraMap K (Poly3 K)) (f.coeff s) * ∏ i : Fin 3, (v i) ^ (s i)).totalDegree
        ≤ ((algebraMap K (Poly3 K)) (f.coeff s)).totalDegree +
          (∏ i : Fin 3, (v i) ^ (s i)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Fin 3, s i := by
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left hprod_deg 0
    _ = s.sum (fun _ e => e) := by rw [zero_add, hsum_eq]
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs

lemma totalDegree_shearY {K : Type*} [Field K] (a b : K) (f : Poly3 K) :
    (shearY a b f).totalDegree = f.totalDegree := by
  apply le_antisymm (totalDegree_shearY_le a b f)
  have h := totalDegree_shearY_le (-a) (-b) (shearY a b f)
  have hinv : shearY (-a) (-b) (shearY a b f) = f := (shearYEquiv a b).symm_apply_apply f
  rwa [hinv] at h

/-- View `Poly3 K` as univariate polynomials in variable `1` (`y`) over `Poly2 K` (variables `x, z`). -/
def toPolyY (K : Type*) [CommRing K] : Poly3 K ≃ₐ[K] (Poly2 K)[X] :=
  (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv K 2)

lemma toPolyY_eval {K : Type*} [CommRing K] (f : Poly3 K) (x y z : K) :
    ((toPolyY K f).map (MvPolynomial.eval ![x, z])).eval y = eval3 f (x, y, z) := by
  unfold toPolyY eval3
  have h := MvPolynomial.eval_eq_eval_mv_eval' ![x, z] y
    (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) f)
  rw [AlgEquiv.trans_apply]
  change ((MvPolynomial.finSuccEquiv K 2 (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) f)).map
    (MvPolynomial.eval ![x, z])).eval y = _
  rw [← h, MvPolynomial.eval_rename]
  apply congrArg (fun v => MvPolynomial.eval v f)
  funext i
  fin_cases i <;> rfl

/-- In `toPolyY K f`, the coefficient of `Y^k` has total degree in `(x, z)` at most `f.totalDegree - k`,
so `(coeff k (toPolyY K f)).totalDegree + k ≤ f.totalDegree` whenever the coeff is nonzero. -/
lemma totalDegree_coeff_toPolyY_add_le {K : Type*} [CommRing K] (f : Poly3 K) (k : ℕ)
    (hk : (toPolyY K f).coeff k ≠ 0) :
    ((toPolyY K f).coeff k).totalDegree + k ≤ f.totalDegree := by
  have hcoeff : ∀ s : Fin 2 →₀ ℕ,
      ((toPolyY K f).coeff k).coeff s =
        f.coeff (Finsupp.equivFunOnFinite.symm ![s 0, k, s 1]) := by
    intro s
    unfold toPolyY
    rw [AlgEquiv.trans_apply]
    change ((MvPolynomial.finSuccEquiv K 2 (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) f)).coeff k).coeff s = _
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    have hren := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 3) 1)
      (Equiv.swap (0 : Fin 3) 1).injective f (Finsupp.equivFunOnFinite.symm ![s 0, k, s 1])
    have heq : Finsupp.cons k s =
        Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 1) (Finsupp.equivFunOnFinite.symm ![s 0, k, s 1]) := by
      ext i
      rw [Finsupp.mapDomain_equiv_apply]
      fin_cases i
      · rfl
      · rfl
      · change s 1 = ![s 0, k, s 1] ((Equiv.swap (0 : Fin 3) 1) 2)
        have hsw : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        rw [hsw]; rfl
    rw [heq, hren]
  rw [MvPolynomial.totalDegree]
  have hsup : Finset.sup ((toPolyY K f).coeff k).support (fun s => s.sum fun _ e => e) + k ≤
      f.totalDegree := by
    have hne : ((toPolyY K f).coeff k).support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    rw [hmax]
    have hcs : ((toPolyY K f).coeff k).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [hcoeff s] at hcs
    have hmem : Finsupp.equivFunOnFinite.symm ![s 0, k, s 1] ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr hcs
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum1 : (s.sum fun _ e => e) = s 0 + s 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    have hsum2 : ((Finsupp.equivFunOnFinite.symm ![s 0, k, s 1] : Fin 3 →₀ ℕ).sum fun _ e => e) =
        s 0 + k + s 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_three]
    omega
  exact hsup

lemma natDegree_toPolyY_le {K : Type*} [CommRing K] (f : Poly3 K) :
    (toPolyY K f).natDegree ≤ f.totalDegree := by
  by_cases h0 : toPolyY K f = 0
  · simp [h0]
  · have hlc : (toPolyY K f).coeff (toPolyY K f).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    have h := totalDegree_coeff_toPolyY_add_le f (toPolyY K f).natDegree hlc
    omega

/-- After a suitable `shearY a b` avoiding a nonzero polynomial `avoid : Poly2 K`, any nonzero
`f : Poly3 K` has `toPolyY K (shearY a b f)` of `natDegree = f.totalDegree` with nonzero constant
leading coefficient in `K`. -/
lemma exists_shearY_leadingCoeff_const_avoid {K : Type*} [Field K] [Infinite K]
    (f : Poly3 K) (hf : f ≠ 0) (avoid : Poly2 K) (havoid : avoid ≠ 0) :
    ∃ a b : K, MvPolynomial.eval ![a, b] avoid ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧
      (toPolyY K (shearY a b f)).natDegree = f.totalDegree ∧
      (toPolyY K (shearY a b f)).leadingCoeff = MvPolynomial.C c := by
  set d := f.totalDegree
  let topPoly : Poly2 K :=
    ∑ s ∈ f.support.filter (fun s => s 0 + s 1 + s 2 = d),
      MvPolynomial.C (f.coeff s) *
        MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 2)
  have htop_ne : topPoly ≠ 0 := by
    have hne : f.support.Nonempty := by rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e)
    have hs₀_sum : s₀ 0 + s₀ 1 + s₀ 2 = d := by
      have h1 : d = s₀.sum (fun _ e => e) := hmax
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      omega
    let m₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![s₀ 0, s₀ 2]
    intro h0
    have hc0 := congrArg (fun p : Poly2 K => p.coeff m₀) h0
    simp only [AddMonoidAlgebra.coeff_zero, topPoly, MvPolynomial.coeff_sum] at hc0
    have hsingle : ∀ s ∈ f.support.filter (fun s => s 0 + s 1 + s 2 = d),
        s ≠ s₀ →
        ((MvPolynomial.C (f.coeff s) *
          MvPolynomial.X (0 : Fin 2) ^ (s 0) * MvPolynomial.X (1 : Fin 2) ^ (s 2)) : Poly2 K).coeff m₀ = 0 := by
      intro s hs hne'
      have hsum : s 0 + s 1 + s 2 = d := (Finset.mem_filter.mp hs).2
      have hmul : (MvPolynomial.C (f.coeff s) *
          MvPolynomial.X (0 : Fin 2) ^ (s 0) * MvPolynomial.X (1 : Fin 2) ^ (s 2) : Poly2 K) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 2]) (f.coeff s) := by
        rw [mul_assoc]
        have hmon : (MvPolynomial.X (0 : Fin 2) : Poly2 K) ^ (s 0) * MvPolynomial.X 1 ^ (s 2) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 2]) (1 : K) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
          apply congrArg (fun m => MvPolynomial.monomial m (1 : K))
          ext i; fin_cases i <;> simp
        rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmul, MvPolynomial.coeff_monomial]
      split_ifs with hm
      · exfalso; apply hne'
        have h0' := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hm
        have h2' := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hm
        simp only [m₀, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0' h2'
        ext i; fin_cases i
        · exact h0'
        · dsimp; omega
        · exact h2'
      · rfl
    rw [Finset.sum_eq_single s₀ hsingle] at hc0
    · have hmul : (MvPolynomial.C (f.coeff s₀) *
          MvPolynomial.X (0 : Fin 2) ^ (s₀ 0) * MvPolynomial.X (1 : Fin 2) ^ (s₀ 2) : Poly2 K) =
          MvPolynomial.monomial m₀ (f.coeff s₀) := by
        rw [mul_assoc]
        have hmon : (MvPolynomial.X (0 : Fin 2) : Poly2 K) ^ (s₀ 0) * MvPolynomial.X 1 ^ (s₀ 2) =
            MvPolynomial.monomial m₀ (1 : K) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
          apply congrArg (fun m => MvPolynomial.monomial m (1 : K))
          ext i; fin_cases i <;> simp [m₀]
        rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmul, MvPolynomial.coeff_monomial] at hc0
      simp only [↓reduceIte] at hc0
      exact (MvPolynomial.mem_support_iff.mp hs₀) hc0
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hs₀, hs₀_sum⟩) hnot
  obtain ⟨ab, hab_both⟩ := exists_eval_ne_zero_mv (mul_ne_zero htop_ne havoid)
  rw [map_mul] at hab_both
  have hab : MvPolynomial.eval ab topPoly ≠ 0 := left_ne_zero_of_mul hab_both
  have hav : MvPolynomial.eval ![ab 0, ab 1] avoid ≠ 0 := by
    have hvec : ![ab 0, ab 1] = ab := by ext i; fin_cases i <;> rfl
    rw [hvec]
    exact right_ne_zero_of_mul hab_both
  refine ⟨ab 0, ab 1, hav, MvPolynomial.eval ab topPoly, hab, ?_⟩
  -- Check coeff d of toPolyY K (shearY (ab 0) (ab 1) f) equals C (eval ab topPoly)
  set g := shearY (ab 0) (ab 1) f
  have hdeg_g : g.totalDegree = d := totalDegree_shearY (ab 0) (ab 1) f
  have hcoeff_d : (toPolyY K g).coeff d = MvPolynomial.C (MvPolynomial.eval ab topPoly) := by
    -- Evaluate both sides as polynomials in (x, z): at every (x, z), coeff d in y of g(x, y, z)
    -- is the degree-d coeff of y ↦ f(x + a*y, y, z + b*y), which equals eval ab topPoly!
    have hpoly_eq : ∀ x z : K,
        MvPolynomial.eval ![x, z] ((toPolyY K g).coeff d) = MvPolynomial.eval ab topPoly := by
      intro x z
      let L : Line3 K := ⟨(x, 0, z), (ab 0, 1, ab 1), by intro h; have := congrArg (fun u => u.2.1) h; simp at this⟩
      have hmap : (toPolyY K g).map (MvPolynomial.eval ![x, z]) = L.restrict f := by
        apply Polynomial.funext
        intro y
        rw [toPolyY_eval, Line3.eval_restrict]
        dsimp [g, L, Line3.point]
        rw [eval3_shearY]
        congr 1
        ext <;> dsimp <;> ring
      have hc : MvPolynomial.eval ![x, z] ((toPolyY K g).coeff d) = (L.restrict f).coeff d := by
        rw [← hmap, Polynomial.coeff_map]
      rw [hc]
      -- Compute coeff d of L.restrict f directly from f's monomial expansion
      unfold Line3.restrict
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      have hsum_coeff : ∀ (t : Finset (Fin 3 →₀ ℕ)) (F : (Fin 3 →₀ ℕ) → K[X]),
          (∑ s ∈ t, F s).coeff d = ∑ s ∈ t, (F s).coeff d := fun t F => by
        simp
      rw [hsum_coeff]
      have hcoeff_mul_top : ∀ (p q : K[X]) (m n : ℕ),
          p.natDegree ≤ m → q.natDegree ≤ n → (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
        intro p q m n hpm hqn
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (m, n)]
        · intro ab hab hne
          have hsum : ab.1 + ab.2 = m + n := Finset.mem_antidiagonal.mp hab
          by_cases h1 : m < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpm h1), zero_mul]
          · have h2 : n < ab.2 := by
              by_contra h2'
              apply hne
              ext <;> dsimp <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqn h2), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot
      have hterm : ∀ s ∈ f.support,
          ((algebraMap K K[X]) (f.coeff s) *
            ∏ i : Fin 3,
              (![Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X,
                 Polynomial.C 0 + Polynomial.C 1 * Polynomial.X,
                 Polynomial.C z + Polynomial.C (ab 1) * Polynomial.X] i) ^ (s i)).coeff d =
          if s 0 + s 1 + s 2 = d then
            f.coeff s * (ab 0) ^ (s 0) * (ab 1) ^ (s 2)
          else 0 := by
        intro s hs
        rw [Polynomial.algebraMap_eq]
        have hle : s 0 + s 1 + s 2 ≤ d := by
          have := MvPolynomial.le_totalDegree hs
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
          exact this
        have hprod : (∏ i : Fin 3,
            (![Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X,
               Polynomial.C 0 + Polynomial.C 1 * Polynomial.X,
               Polynomial.C z + Polynomial.C (ab 1) * Polynomial.X] i) ^ (s i)) =
            (Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X) ^ (s 0) *
            (Polynomial.X) ^ (s 1) *
            (Polynomial.C z + Polynomial.C (ab 1) * Polynomial.X) ^ (s 2) := by
          simp [Fin.prod_univ_three, mul_assoc]
        rw [hprod]
        have hd_le : ∀ (u v : K) (k : ℕ),
            ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k).natDegree ≤ k ∧
            ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k).coeff k = v ^ k := by
          intro u v k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ]
            have hdeg1 : (Polynomial.C u + Polynomial.C v * Polynomial.X).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans
                (max_le (by simp) ((Polynomial.natDegree_mul_le).trans
                  (by simp)))
            constructor
            · exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ihk.1 hdeg1)
            · rw [hcoeff_mul_top _ _ k 1 ihk.1 hdeg1, ihk.2]
              have hc1 : (Polynomial.C u + Polynomial.C v * Polynomial.X).coeff 1 = v := by simp
              rw [hc1, pow_succ]
        have hdeg_all :
            ((Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X) ^ (s 0) *
              Polynomial.X ^ (s 1) *
              (Polynomial.C z + Polynomial.C (ab 1) * Polynomial.X) ^ (s 2)).natDegree ≤
              s 0 + s 1 + s 2 := by
          refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ (hd_le z (ab 1) (s 2)).1)
          refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hd_le x (ab 0) (s 0)).1 ?_)
          simp
        split_ifs with heq
        · rw [Polynomial.coeff_C_mul, ← heq]
          have hdeg01 : ((Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X) ^ (s 0) *
              Polynomial.X ^ (s 1)).natDegree ≤ s 0 + s 1 :=
            (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hd_le x (ab 0) (s 0)).1 (by simp))
          rw [hcoeff_mul_top _ _ (s 0 + s 1) (s 2) hdeg01 (hd_le z (ab 1) (s 2)).1,
            hcoeff_mul_top _ _ (s 0) (s 1) (hd_le x (ab 0) (s 0)).1 (by simp : (Polynomial.X ^ (s 1) : K[X]).natDegree ≤ s 1),
            (hd_le x (ab 0) (s 0)).2, (hd_le z (ab 1) (s 2)).2, Polynomial.coeff_X_pow_self, mul_one]
          ring
        · rw [Polynomial.coeff_C_mul]
          have hlt : ((Polynomial.C x + Polynomial.C (ab 0) * Polynomial.X) ^ (s 0) *
              Polynomial.X ^ (s 1) *
              (Polynomial.C z + Polynomial.C (ab 1) * Polynomial.X) ^ (s 2)).natDegree < d := by
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      simp [topPoly, map_sum, map_mul, map_pow]
    -- A Poly2 K vanishing everywhere over infinite K is 0
    have hdiff0 : (toPolyY K g).coeff d - MvPolynomial.C (MvPolynomial.eval ab topPoly) = 0 := by
      by_contra hne
      obtain ⟨xz, hxz⟩ := exists_eval_ne_zero_mv hne
      have heq := hpoly_eq (xz 0) (xz 1)
      have hxz' : MvPolynomial.eval ![xz 0, xz 1] ((toPolyY K g).coeff d -
          MvPolynomial.C (MvPolynomial.eval ab topPoly)) ≠ 0 := by
        have hvec : ![xz 0, xz 1] = xz := by ext i; fin_cases i <;> rfl
        rwa [hvec]
      rw [map_sub, MvPolynomial.eval_C, heq, sub_self] at hxz'
      exact hxz' rfl
    exact sub_eq_zero.mp hdiff0
  have hnd_le : (toPolyY K g).natDegree ≤ d := by
    rw [← hdeg_g]
    exact natDegree_toPolyY_le g
  have hnd_ge : d ≤ (toPolyY K g).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hcoeff_d]
    intro h0
    exact hab (MvPolynomial.C_injective (Fin 2) K (by simpa using h0))
  have hnd : (toPolyY K g).natDegree = d := le_antisymm hnd_le hnd_ge
  refine ⟨hnd, ?_⟩
  rw [Polynomial.leadingCoeff, hnd, hcoeff_d]

/-- Degree bound for the resultant in `y` of two polynomials `f, g : Poly3 K`:
`(resultant (toPolyY K f) (toPolyY K g) df dg).totalDegree ≤ df * dg`
whenever `f.totalDegree ≤ df` and `g.totalDegree ≤ dg`. -/
lemma totalDegree_resultant_toPolyY_le {K : Type*} [CommRing K]
    (f g : Poly3 K) (df dg : ℕ)
    (hdf : f.totalDegree ≤ df) (hdg : g.totalDegree ≤ dg) :
    (Polynomial.resultant (toPolyY K f) (toPolyY K g) df dg).totalDegree ≤ df * dg := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro σ _
  by_cases hzero : ∃ j : Fin (df + dg),
      Polynomial.sylvester (toPolyY K f) (toPolyY K g) df dg (σ j) j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hprod0 : (∏ j : Fin (df + dg),
        Polynomial.sylvester (toPolyY K f) (toPolyY K g) df dg (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    simp [hprod0]
  push Not at hzero
  have hsmul : (Equiv.Perm.sign σ • ∏ j : Fin (df + dg),
      Polynomial.sylvester (toPolyY K f) (toPolyY K g) df dg (σ j) j).totalDegree ≤
      (∏ j : Fin (df + dg),
        Polynomial.sylvester (toPolyY K f) (toPolyY K g) df dg (σ j) j).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · simp only [h1, Units.neg_smul, one_smul]
      rw [← neg_one_smul K]
      exact MvPolynomial.totalDegree_smul_le (-1 : K) _
  refine hsmul.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  have hcol : ∀ j : Fin (df + dg),
      (Polynomial.sylvester (toPolyY K f) (toPolyY K g) df dg (σ j) j).totalDegree + (σ j).1 ≤
      if j.1 < df then dg + j.1 else df + (j.1 - df) := by
    intro j
    refine j.addCases (fun j₁ => ?_) (fun j₁ => ?_)
    · have hne := hzero (Fin.castAdd dg j₁)
      simp only [Fin.val_castAdd, j₁.2, ↓reduceIte]
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      by_cases hmem : (σ (Fin.castAdd dg j₁)).1 ∈ Set.Icc (j₁ : ℕ) (j₁ + dg)
      · simp only [hmem, ↓reduceIte] at hne ⊢
        rcases hmem with ⟨hlo, _⟩
        have hdeg := totalDegree_coeff_toPolyY_add_le g ((σ (Fin.castAdd dg j₁)).1 - j₁.1) hne
        omega
      · simp only [hmem, ↓reduceIte] at hne
        exact False.elim (hne rfl)
    · have hne := hzero (Fin.natAdd df j₁)
      have hjge : ¬ df + j₁.1 < df := by omega
      simp only [Fin.val_natAdd, hjge, ↓reduceIte, Nat.add_sub_cancel_left]
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      by_cases hmem : (σ (Fin.natAdd df j₁)).1 ∈ Set.Icc (j₁ : ℕ) (j₁ + df)
      · simp only [hmem, ↓reduceIte] at hne ⊢
        rcases hmem with ⟨hlo, _⟩
        have hdeg := totalDegree_coeff_toPolyY_add_le f ((σ (Fin.natAdd df j₁)).1 - j₁.1) hne
        omega
      · simp only [hmem, ↓reduceIte] at hne
        exact False.elim (hne rfl)
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (df + dg)))) => hcol j
  rw [Finset.sum_add_distrib] at hsum_le
  have hσsum : ∑ j : Fin (df + dg), (σ j).1 = ∑ j : Fin (df + dg), j.1 :=
    Equiv.sum_comp σ (fun j : Fin (df + dg) => j.1)
  have hfin_sum : ∀ n : ℕ, 2 * (∑ j : Fin n, j.1) + n = n * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  have hrhs_eq : (∑ j : Fin (df + dg), if j.1 < df then dg + j.1 else df + (j.1 - df)) =
      2 * (df * dg) + (∑ j₁ : Fin df, j₁.1) + (∑ j₁ : Fin dg, j₁.1) := by
    rw [Fin.sum_univ_add]
    have hL : (∑ j₁ : Fin df, if (Fin.castAdd dg j₁).1 < df then dg + (Fin.castAdd dg j₁).1
        else df + ((Fin.castAdd dg j₁).1 - df)) = df * dg + ∑ j₁ : Fin df, j₁.1 := by
      have h1 : ∀ j₁ : Fin df, (if (Fin.castAdd dg j₁).1 < df then dg + (Fin.castAdd dg j₁).1
          else df + ((Fin.castAdd dg j₁).1 - df)) = dg + j₁.1 := by
        intro j₁; simp [j₁.2]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hR : (∑ j₁ : Fin dg, if (Fin.natAdd df j₁).1 < df then dg + (Fin.natAdd df j₁).1
        else df + ((Fin.natAdd df j₁).1 - df)) = dg * df + ∑ j₁ : Fin dg, j₁.1 := by
      have h1 : ∀ j₁ : Fin dg, (if (Fin.natAdd df j₁).1 < df then dg + (Fin.natAdd df j₁).1
          else df + ((Fin.natAdd df j₁).1 - df)) = df + j₁.1 := by
        intro j₁; simp
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [hL, hR]
    ring
  have h1 := hfin_sum (df + dg)
  have h2 := hfin_sum df
  have h3 := hfin_sum dg
  rw [hσsum, hrhs_eq] at hsum_le
  nlinarith

private lemma irreducible_map_algEquiv {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) {x : A}
    (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit (by simpa using hu.map e.symm.toRingHom), ?_⟩
  intro a b hab
  have h1 : x = e.symm a * e.symm b := by
    have := congrArg e.symm hab
    simpa [map_mul] using this
  rcases hx.isUnit_or_isUnit h1 with ha | hb
  · left; simpa using ha.map e.toRingHom
  · right; simpa using hb.map e.toRingHom

private lemma dvd_of_map_algEquiv_dvd {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) {x y : A}
    (h : e x ∣ e y) : x ∣ y := by
  rcases h with ⟨z, hz⟩
  refine ⟨e.symm z, ?_⟩
  have := congrArg e.symm hz
  simpa [map_mul] using this

/-- If `f` is irreducible in `Poly3 K`, `¬ f ∣ g`, and `toPolyY K f` has nonzero constant leading
coefficient, then `resultant (toPolyY K f) (toPolyY K g)` is nonzero in `Poly2 K`. -/
lemma resultant_toPolyY_ne_zero_of_irreducible {K : Type*} [Field K]
    {f g : Poly3 K} (hf_irr : Irreducible f) (hndvd : ¬ f ∣ g)
    {c : K} (hc : c ≠ 0) (hlc : (toPolyY K f).leadingCoeff = MvPolynomial.C c) :
    Polynomial.resultant (toPolyY K f) (toPolyY K g) ≠ 0 := by
  let F := FractionRing (Poly2 K)
  let φ : Poly2 K →+* F := algebraMap (Poly2 K) F
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Poly2 K) F
  let pf : (Poly2 K)[X] := toPolyY K f
  let pg : (Poly2 K)[X] := toPolyY K g
  have hpf_prim : pf.IsPrimitive := by
    intro r hr
    rcases hr with ⟨q, hq⟩
    have hcoeff := congrArg (fun p : (Poly2 K)[X] => p.coeff pf.natDegree) hq
    rw [Polynomial.coeff_C_mul] at hcoeff
    change pf.leadingCoeff = r * q.coeff pf.natDegree at hcoeff
    rw [hlc] at hcoeff
    have hunit : IsUnit (MvPolynomial.C c : Poly2 K) := (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    exact isUnit_of_dvd_unit ⟨q.coeff pf.natDegree, hcoeff⟩ hunit
  have hcop_F : IsCoprime (pf.map φ) (pg.map φ) := by
    have hpf_irr : Irreducible pf := irreducible_map_algEquiv (toPolyY K) hf_irr
    have hpf_irr_F : Irreducible (pf.map φ) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hpf_prim).mp hpf_irr
    apply hpf_irr_F.isCoprime_or_dvd (pg.map φ) |>.resolve_right
    intro hdvd_F
    have hdvd_R : pf ∣ pg :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map F hpf_prim).mpr hdvd_F
    exact hndvd (dvd_of_map_algEquiv_dvd (toPolyY K) hdvd_R)
  have hres_F_ne : Polynomial.resultant (pf.map φ) (pg.map φ) ≠ 0 :=
    Polynomial.resultant_ne_zero (pf.map φ) (pg.map φ) hcop_F
  intro hres0
  apply hres_F_ne
  have hndf : (pf.map φ).natDegree = pf.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hndg : (pg.map φ).natDegree = pg.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  rw [Polynomial.resultant, hndf, hndg]
  change Polynomial.resultant (pf.map φ) (pg.map φ) pf.natDegree pg.natDegree = 0
  rw [Polynomial.resultant_map_map, hres0, map_zero]

/-- If `f` and `g` share a root `y` when specialized at `(x, z)`, then `resultant (toPolyY K f) (toPolyY K g)`
vanishes at `(x, z)`. -/
lemma eval_resultant_toPolyY_eq_zero_of_common_root {K : Type*} [CommRing K]
    (f g : Poly3 K) (x y z : K) (hf : eval3 f (x, y, z) = 0) (hg : eval3 g (x, y, z) = 0)
    (hdeg : (toPolyY K f).natDegree ≠ 0 ∨ (toPolyY K g).natDegree ≠ 0) :
    MvPolynomial.eval ![x, z] (Polynomial.resultant (toPolyY K f) (toPolyY K g)) = 0 := by
  obtain ⟨u, v, _, _, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (toPolyY K f) (toPolyY K g) le_rfl le_rfl hdeg
  have hev := congrArg (fun p : (Poly2 K)[X] => (p.map (MvPolynomial.eval ![x, z])).eval y) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, toPolyY_eval] at hev
  rw [hf, hg, zero_mul, zero_mul, add_zero] at hev
  exact hev.symm

/-- Hypersurface Nullstellensatz on a Zariski-open subset over an algebraically closed field:
if `f` is irreducible, `¬ f ∣ W`, and `g` vanishes at every point of `V(f) \ V(W)`, then `f ∣ g`. -/
theorem dvd_of_vanish_open {K : Type*} [Field K] [IsAlgClosed K]
    {f g W : Poly3 K} (hf_irr : Irreducible f) (hW : ¬ f ∣ W)
    (hvan : ∀ p : Pt3 K, eval3 f p = 0 → eval3 W p ≠ 0 → eval3 g p = 0) :
    f ∣ g := by
  have hvan_prod : ∀ p : Pt3 K, eval3 f p = 0 → eval3 (g * W) p = 0 := by
    intro p hfp
    rw [eval3_mul]
    by_cases hWp : eval3 W p = 0
    · simp [hWp]
    · rw [hvan p hfp hWp, zero_mul]
  suffices hprod : f ∣ g * W by
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr).dvd_or_dvd hprod |>.resolve_right hW
  by_contra hndvd
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  obtain ⟨a, b, _, c, hc, hnd, hlc⟩ := exists_shearY_leadingCoeff_const_avoid f hf_ne 1 one_ne_zero
  let e := shearYEquiv a b
  let f' := shearY a b f
  let h' := shearY a b (g * W)
  have hf'_irr : Irreducible f' := irreducible_map_algEquiv e hf_irr
  have hndvd' : ¬ f' ∣ h' := fun hd => hndvd (dvd_of_map_algEquiv_dvd e hd)
  have hres_ne : Polynomial.resultant (toPolyY K f') (toPolyY K h') ≠ 0 :=
    resultant_toPolyY_ne_zero_of_irreducible hf'_irr hndvd' hc hlc
  obtain ⟨xz, hxz⟩ := exists_eval_ne_zero_mv hres_ne
  have hf_deg_pos : 0 < f.totalDegree := by
    by_contra h0
    have hd0 : f.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    apply hf_irr.not_isUnit
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr (fun h => hf_ne (by rw [hC, h, map_zero]))).map MvPolynomial.C
  let py : K[X] := (toPolyY K f').map (MvPolynomial.eval ![xz 0, xz 1])
  have hpy_deg : py.natDegree = f.totalDegree := by
    have hcoeff : py.coeff f.totalDegree = c := by
      dsimp [py]
      rw [Polynomial.coeff_map, ← hnd]
      change MvPolynomial.eval ![xz 0, xz 1] (toPolyY K f').leadingCoeff = c
      rw [hlc, MvPolynomial.eval_C]
    apply le_antisymm
    · exact Polynomial.natDegree_map_le.trans hnd.le
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc)
  have hpy_pos : 0 < py.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hpy_deg; simp at hpy_deg; omega)]
    exact_mod_cast (by rw [hpy_deg]; exact hf_deg_pos)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root py (ne_of_gt hpy_pos)
  have hf'_zero : eval3 f' (xz 0, y, xz 1) = 0 := by
    rw [← toPolyY_eval]
    exact hy
  have hh'_zero : eval3 h' (xz 0, y, xz 1) = 0 := by
    dsimp [h', f'] at hf'_zero ⊢
    rw [eval3_shearY] at hf'_zero ⊢
    exact hvan_prod _ hf'_zero
  have hres_zero := eval_resultant_toPolyY_eq_zero_of_common_root f' h' (xz 0) y (xz 1)
    hf'_zero hh'_zero (Or.inl (by rw [hnd]; omega))
  have hvec : ![xz 0, xz 1] = xz := by ext i; fin_cases i <;> rfl
  rw [hvec] at hres_zero
  exact hxz hres_zero

/-- A nonzero bivariate polynomial `R : Poly2 K` over an infinite field vanishes on at most
`R.totalDegree` pairwise-distinct affine lines in `K^2`. -/
lemma card_lines2_le_totalDegree {K : Type*} [Field K] [Infinite K]
    (R : Poly2 K) (hR : R ≠ 0)
    (ι : Type*) (S : Finset ι) (p0 v : ι → K × K)
    (hv : ∀ i ∈ S, v i ≠ (0, 0))
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ({q : K × K | ∃ t : K, (p0 i).1 + t * (v i).1 = q.1 ∧ (p0 i).2 + t * (v i).2 = q.2} : Set _) ≠
      {q : K × K | ∃ t : K, (p0 j).1 + t * (v j).1 = q.1 ∧ (p0 j).2 + t * (v j).2 = q.2})
    (hvan : ∀ i ∈ S, ∀ t : K,
      MvPolynomial.eval ![(p0 i).1 + t * (v i).1, (p0 i).2 + t * (v i).2] R = 0) :
    S.card ≤ R.totalDegree := by
  classical
  -- Pick a basepoint (u0, w0) with R(u0, w0) ≠ 0, and a direction (d1, d2) such that
  -- the line Λ(s) = (u0 + s*d1, w0 + s*d2) is not parallel to any line in S and hits all lines in S
  -- at pairwise-distinct parameters s_i.
  obtain ⟨uw, huw⟩ := exists_eval_ne_zero_mv hR
  set u0 := uw 0
  set w0 := uw 1
  have huw' : MvPolynomial.eval ![u0, w0] R ≠ 0 := by
    have hvec : ![u0, w0] = uw := by ext i; fin_cases i <;> rfl
    rwa [hvec]
  -- Avoid directions (d1, d2) parallel to v i (linear form (v i).2 * d1 - (v i).1 * d2 = 0)
  -- and directions where two lines i ≠ j intersect Λ at the same parameter s (i.e. Λ passes through
  -- the unique intersection point q_ij of lines i and j, if they are non-parallel).
  let badDir : Finset (Poly2 K) :=
    S.image (fun i => MvPolynomial.C (v i).2 * MvPolynomial.X 0 - MvPolynomial.C (v i).1 * MvPolynomial.X 1) ∪
    ((S ×ˢ S).filter (fun ij => ij.1 ≠ ij.2 ∧ (v ij.1).1 * (v ij.2).2 - (v ij.1).2 * (v ij.2).1 ≠ 0)).image
      (fun ij =>
        let det := (v ij.1).1 * (v ij.2).2 - (v ij.1).2 * (v ij.2).1
        let t1 := (((p0 ij.2).1 - (p0 ij.1).1) * (v ij.2).2 - ((p0 ij.2).2 - (p0 ij.1).2) * (v ij.2).1) / det
        let qx := (p0 ij.1).1 + t1 * (v ij.1).1
        let qy := (p0 ij.1).2 + t1 * (v ij.1).2
        MvPolynomial.C (qy - w0) * MvPolynomial.X 0 - MvPolynomial.C (qx - u0) * MvPolynomial.X 1)
  have hbad_ne : ∀ P ∈ badDir, P ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      intro h0
      have hv_ne := hv i hi
      have hc0 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hc1 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero, map_zero] at hc0 hc1
      exact hv_ne (Prod.ext hc1 hc0)
    · rcases Finset.mem_image.mp h2 with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_filter.mp hij with ⟨hijS, hne, hdet⟩
      rcases Finset.mem_product.mp hijS with ⟨hi, hj⟩
      intro h0
      have hc0 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hc1 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero, map_zero] at hc0 hc1
      -- qx = u0 and qy = w0 means (u0, w0) lies on line i, contradicting R(u0, w0) ≠ 0!
      have hqx : (p0 i).1 + ((((p0 j).1 - (p0 i).1) * (v j).2 - ((p0 j).2 - (p0 i).2) * (v j).1) /
          ((v i).1 * (v j).2 - (v i).2 * (v j).1)) * (v i).1 = u0 := sub_eq_zero.mp hc1
      have hqy : (p0 i).2 + ((((p0 j).1 - (p0 i).1) * (v j).2 - ((p0 j).2 - (p0 i).2) * (v j).1) /
          ((v i).1 * (v j).2 - (v i).2 * (v j).1)) * (v i).2 = w0 := sub_eq_zero.mp hc0
      have hR0 := hvan i hi ((((p0 j).1 - (p0 i).1) * (v j).2 - ((p0 j).2 - (p0 i).2) * (v j).1) /
          ((v i).1 * (v j).2 - (v i).2 * (v j).1))
      rw [hqx, hqy] at hR0
      exact huw' hR0
  obtain ⟨dvec, hdvec⟩ := exists_eval_forall_ne_zero_mv badDir hbad_ne
  set d1 := dvec 0
  set d2 := dvec 1
  -- Restrict R to Λ(s) = (u0 + s*d1, w0 + s*d2)
  let Rline : K[X] := MvPolynomial.aeval
    ![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
      Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] R
  have hRline_eval : ∀ s : K, Rline.eval s = MvPolynomial.eval ![u0 + s * d1, w0 + s * d2] R := by
    intro s
    have h : (Polynomial.aeval s).comp (MvPolynomial.aeval
        ![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
          Polynomial.C w0 + Polynomial.C d2 * Polynomial.X]) =
        MvPolynomial.aeval ![u0 + s * d1, w0 + s * d2] := by
      apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> (simp; ring)
    have h1 := AlgHom.congr_fun h R
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h1
    simpa [Rline, MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h1
  have hRline_ne : Rline ≠ 0 := by
    intro h0
    have hev := hRline_eval 0
    rw [h0, Polynomial.eval_zero] at hev
    simp only [zero_mul, add_zero] at hev
    exact huw' hev.symm
  have hRline_deg : Rline.natDegree ≤ R.totalDegree := by
    unfold Rline
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro s hs
    dsimp only [Function.comp_apply]
    have hdeg_var : ∀ k : Fin 2,
        ((![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
            Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] k : K[X]) ^ (s k)).natDegree ≤ s k := by
      intro k
      refine (Polynomial.natDegree_pow_le).trans ?_
      have h1 : (![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
            Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] k : K[X]).natDegree ≤ 1 := by
        fin_cases k <;>
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_mul_le).trans
              (by simp)))
      calc s k * _ ≤ s k * 1 := Nat.mul_le_mul_left _ h1
        _ = s k := mul_one _
    calc
      ((algebraMap K K[X]) (R.coeff s) * ∏ k : Fin 2,
          (![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
             Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] k) ^ (s k)).natDegree
          ≤ ((algebraMap K K[X]) (R.coeff s)).natDegree +
            (∏ k : Fin 2,
              (![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
                 Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] k) ^ (s k)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ k : Fin 2,
            ((![Polynomial.C u0 + Polynomial.C d1 * Polynomial.X,
                Polynomial.C w0 + Polynomial.C d2 * Polynomial.X] k) ^ (s k)).natDegree := by
            rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C]
            exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
      _ ≤ ∑ k : Fin 2, s k := by
            rw [zero_add]
            exact Finset.sum_le_sum fun k _ => hdeg_var k
      _ ≤ R.totalDegree := by
            have h := MvPolynomial.le_totalDegree hs
            simpa [Finsupp.sum_fintype] using h
  -- Map each i ∈ S to the unique intersection parameter s_i of line i with Λ
  let sOf (i : ι) : K :=
    (((p0 i).1 - u0) * (v i).2 - ((p0 i).2 - w0) * (v i).1) / (d1 * (v i).2 - d2 * (v i).1)
  have hden_ne : ∀ i ∈ S, d1 * (v i).2 - d2 * (v i).1 ≠ 0 := by
    intro i hi
    have hmem : MvPolynomial.C (v i).2 * MvPolynomial.X 0 - MvPolynomial.C (v i).1 * MvPolynomial.X 1 ∈ badDir :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hne := hdvec _ hmem
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hne
    simpa [d1, d2, mul_comm] using hne
  have hits_line : ∀ i ∈ S, ∃ t : K,
      u0 + sOf i * d1 = (p0 i).1 + t * (v i).1 ∧ w0 + sOf i * d2 = (p0 i).2 + t * (v i).2 := by
    intro i hi
    set D : K := d1 * (v i).2 - d2 * (v i).1
    have hd : D ≠ 0 := hden_ne i hi
    refine ⟨(((p0 i).1 - u0) * d2 - ((p0 i).2 - w0) * d1) / D, ?_, ?_⟩
    · apply mul_right_cancel₀ hd
      dsimp only [sOf]
      change (u0 + (((p0 i).1 - u0) * (v i).2 - ((p0 i).2 - w0) * (v i).1) / D * d1) * D =
        ((p0 i).1 + (((p0 i).1 - u0) * d2 - ((p0 i).2 - w0) * d1) / D * (v i).1) * D
      have h1 : ∀ a b : K, (a / D * b) * D = a * b := fun a b => by
        rw [mul_right_comm, div_mul_cancel₀ _ hd]
      rw [add_mul, add_mul, h1, h1]
      dsimp [D]; ring
    · apply mul_right_cancel₀ hd
      dsimp only [sOf]
      change (w0 + (((p0 i).1 - u0) * (v i).2 - ((p0 i).2 - w0) * (v i).1) / D * d2) * D =
        ((p0 i).2 + (((p0 i).1 - u0) * d2 - ((p0 i).2 - w0) * d1) / D * (v i).2) * D
      have h1 : ∀ a b : K, (a / D * b) * D = a * b := fun a b => by
        rw [mul_right_comm, div_mul_cancel₀ _ hd]
      rw [add_mul, add_mul, h1, h1]
      dsimp [D]; ring
  have hroot : ∀ i ∈ S, Rline.eval (sOf i) = 0 := by
    intro i hi
    obtain ⟨t, ht1, ht2⟩ := hits_line i hi
    rw [hRline_eval, ht1, ht2]
    exact hvan i hi t
  have hinj : Set.InjOn sOf (S : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨ti, hti1, hti2⟩ := hits_line i hi
    obtain ⟨tj, htj1, htj2⟩ := hits_line j hj
    rw [heq] at hti1 hti2
    have hq1 : (p0 i).1 + ti * (v i).1 = (p0 j).1 + tj * (v j).1 := hti1.symm.trans htj1
    have hq2 : (p0 i).2 + ti * (v i).2 = (p0 j).2 + tj * (v j).2 := hti2.symm.trans htj2
    by_cases hdet : (v i).1 * (v j).2 - (v i).2 * (v j).1 = 0
    · apply hdist i hi j hj hne
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq]
      have hscale : ∃ lam : K, lam ≠ 0 ∧ (v j).1 = lam * (v i).1 ∧ (v j).2 = lam * (v i).2 := by
        have hvi := hv i hi
        have hvj := hv j hj
        by_cases h1 : (v i).1 ≠ 0
        · refine ⟨(v j).1 / (v i).1, ?_, ?_, ?_⟩
          · intro h0
            have hvj1 : (v j).1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h1
            rw [hvj1, mul_zero, sub_zero] at hdet
            have hvj2 : (v j).2 = 0 := (mul_eq_zero.mp hdet).resolve_left h1
            exact hvj (Prod.ext hvj1 hvj2)
          · field_simp [h1]
          · field_simp [h1]; linear_combination hdet
        · push Not at h1
          have h2 : (v i).2 ≠ 0 := fun h2 => hvi (Prod.ext h1 h2)
          refine ⟨(v j).2 / (v i).2, ?_, ?_, ?_⟩
          · intro h0
            have hvj2 : (v j).2 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2
            rw [h1, zero_mul, zero_sub, neg_eq_zero] at hdet
            have hvj1 : (v j).1 = 0 := (mul_eq_zero.mp hdet).resolve_left h2
            exact hvj (Prod.ext hvj1 hvj2)
          · rw [h1, mul_zero]
            rw [h1, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left h2
          · field_simp [h2]
      obtain ⟨lam, hlam, hlam1, hlam2⟩ := hscale
      constructor
      · rintro ⟨t, hx, hy⟩
        refine ⟨tj + (t - ti) / lam, ?_, ?_⟩
        · rw [hlam1] at hq1 ⊢; field_simp [hlam]; linear_combination hx - hq1
        · rw [hlam2] at hq2 ⊢; field_simp [hlam]; linear_combination hy - hq2
      · rintro ⟨t, hx, hy⟩
        refine ⟨ti + lam * (t - tj), ?_, ?_⟩
        · rw [hlam1] at hq1 hx; linear_combination hq1 + hx
        · rw [hlam2] at hq2 hy; linear_combination hq2 + hy
    · have hti_eq : ti = (((p0 j).1 - (p0 i).1) * (v j).2 - ((p0 j).2 - (p0 i).2) * (v j).1) /
          ((v i).1 * (v j).2 - (v i).2 * (v j).1) := by
        rw [eq_div_iff hdet]
        linear_combination (v j).2 * hq1 - (v j).1 * hq2
      let Pbad : Poly2 K :=
        let det := (v i).1 * (v j).2 - (v i).2 * (v j).1
        let t1 := (((p0 j).1 - (p0 i).1) * (v j).2 - ((p0 j).2 - (p0 i).2) * (v j).1) / det
        let qx := (p0 i).1 + t1 * (v i).1
        let qy := (p0 i).2 + t1 * (v i).2
        MvPolynomial.C (qy - w0) * MvPolynomial.X 0 - MvPolynomial.C (qx - u0) * MvPolynomial.X 1
      have hmem : Pbad ∈ badDir :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne, hdet⟩, rfl⟩)
      have hne_bad := hdvec _ hmem
      simp only [Pbad, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hne_bad
      rw [← hti_eq, ← hti1, ← hti2] at hne_bad
      apply hne_bad
      change (w0 + sOf j * d2 - w0) * d1 - (u0 + sOf j * d1 - u0) * d2 = 0
      ring
  have hsub : S.image sOf ⊆ Rline.roots.toFinset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRline_ne, Polynomial.IsRoot.def]
    exact hroot i hi
  calc
    S.card = (S.image sOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Rline.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Rline.roots.card := Multiset.toFinset_card_le _
    _ ≤ Rline.natDegree := Polynomial.card_roots' _
    _ ≤ R.totalDegree := hRline_deg

private lemma totalDegree_resultant_toPolyY_le_of_const_lc {K : Type*} [Field K]
    (f' g' : Poly3 K) (df dg : ℕ) (c : K) (hc : c ≠ 0)
    (hnd_f : (toPolyY K f').natDegree = df)
    (hlc_f : (toPolyY K f').leadingCoeff = MvPolynomial.C c)
    (hdf : f'.totalDegree ≤ df) (hdg : g'.totalDegree ≤ dg) :
    (Polynomial.resultant (toPolyY K f') (toPolyY K g')).totalDegree ≤ df * dg := by
  have hdg' : (toPolyY K g').natDegree ≤ dg := (natDegree_toPolyY_le g').trans hdg
  set k := dg - (toPolyY K g').natDegree
  have hmul := Polynomial.resultant_add_right_deg (toPolyY K f') (toPolyY K g')
    (toPolyY K f').natDegree (toPolyY K g').natDegree k le_rfl
  have hadd : (toPolyY K g').natDegree + k = dg := Nat.add_sub_of_le hdg'
  rw [hadd, hnd_f] at hmul
  have hlc_val : (toPolyY K f').coeff df = MvPolynomial.C c := by
    rw [← hnd_f]; exact hlc_f
  rw [hlc_val] at hmul
  set R := Polynomial.resultant (toPolyY K f') (toPolyY K g')
  have hR_eq : MvPolynomial.C (c ^ k) * R =
      Polynomial.resultant (toPolyY K f') (toPolyY K g') df dg := by
    rw [map_pow]
    simpa [R, hnd_f, mul_comm] using hmul.symm
  have hcpow : c ^ k ≠ 0 := pow_ne_zero _ hc
  have hdeg_eq : (MvPolynomial.C (c ^ k) * R).totalDegree = R.totalDegree := by
    apply le_antisymm
    · rw [MvPolynomial.C_mul']
      exact MvPolynomial.totalDegree_smul_le _ _
    · have hinv : R = MvPolynomial.C ((c ^ k)⁻¹) * (MvPolynomial.C (c ^ k) * R) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcpow, map_one, one_mul]
      conv_lhs => rw [hinv]
      rw [MvPolynomial.C_mul']
      exact MvPolynomial.totalDegree_smul_le _ _
  rw [← hdeg_eq, hR_eq]
  exact totalDegree_resultant_toPolyY_le f' g' df dg hdf hdg

/-- 2D Bézout bound for lines: if `f` is irreducible in `Poly3 K`, `¬ f ∣ g`, and `Lset` is a
finset of lines with pairwise-distinct point sets on which both `f` and `g` vanish, then
`Lset.card ≤ f.totalDegree * g.totalDegree`. -/
theorem card_lines_le_mul_deg {K : Type*} [Field K] [IsAlgClosed K]
    {f g : Poly3 K} (hf_irr : Irreducible f) (hndvd : ¬ f ∣ g)
    (Lset : Finset (Line3 K))
    (hdist : ∀ L₁ ∈ Lset, ∀ L₂ ∈ Lset, L₁ ≠ L₂ → L₁.pts ≠ L₂.pts)
    (hfvan : ∀ L ∈ Lset, L.restrict f = 0)
    (hgvan : ∀ L ∈ Lset, L.restrict g = 0) :
    Lset.card ≤ f.totalDegree * g.totalDegree := by
  classical
  by_cases hL0 : Lset.card = 0
  · omega
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  -- Build avoidance polynomials in (a, b) ensuring:
  -- (1) No line L ∈ Lset has (mapLine L) parallel to y-axis;
  -- (2) Any two distinct lines L₁ ≠ L₂ ∈ Lset project to distinct 2D lines in the (x, z)-plane.
  let avoidDir : Finset (Poly2 K) :=
    (Lset.filter (fun L => L.v.2.1 ≠ 0)).image
      (fun L => MvPolynomial.C L.v.1 - MvPolynomial.C L.v.2.1 * MvPolynomial.X 0)
  have havoidDir_ne : ∀ P ∈ avoidDir, P ≠ 0 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨L, hL, rfl⟩
    have hv2 : L.v.2.1 ≠ 0 := (Finset.mem_filter.mp hL).2
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) h0
    have h2 := congrArg (MvPolynomial.eval ![0, 0]) h0
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      mul_one, mul_zero, sub_zero, map_zero] at h1 h2
    rw [h2, zero_sub, neg_eq_zero] at h1
    exact hv2 h1
  -- For each pair L₁ ≠ L₂, pick a point q3 ∈ L₂.pts \ L₁.pts and form normal vector n = v₁ × (q3 - p1) ≠ 0
  have hex_off : ∀ L₁ ∈ Lset, ∀ L₂ ∈ Lset, L₁ ≠ L₂ → ∃ q : Pt3 K, q ∈ L₂.pts ∧ q ∉ L₁.pts := by
    intro L₁ h₁ L₂ h₂ hne
    by_contra hall
    push Not at hall
    -- L₂.pts ⊆ L₁.pts for two lines implies L₁.pts = L₂.pts!
    apply hdist L₁ h₁ L₂ h₂ hne
    have hsub : L₂.pts ⊆ L₁.pts := fun q hq => hall q hq
    obtain ⟨t0, ht0⟩ := hsub ⟨0, rfl⟩
    obtain ⟨t1, ht1⟩ := hsub ⟨1, rfl⟩
    have ht01 : t0 ≠ t1 := by
      intro heq
      subst heq
      have h01 : L₂.point 0 = L₂.point 1 := ht0.symm.trans ht1
      have : (0 : K) = 1 := L₂.point_injective h01
      exact zero_ne_one this
    have hv2_eq : L₂.v = ((t1 - t0) * L₁.v.1, (t1 - t0) * L₁.v.2.1, (t1 - t0) * L₁.v.2.2) := by
      have h1 := congrArg Prod.fst ht0
      have h2 := congrArg (fun u => u.2.1) ht0
      have h3 := congrArg (fun u => u.2.2) ht0
      have h4 := congrArg Prod.fst ht1
      have h5 := congrArg (fun u => u.2.1) ht1
      have h6 := congrArg (fun u => u.2.2) ht1
      simp only [Line3.point, zero_mul, add_zero, one_mul] at h1 h2 h3 h4 h5 h6
      ext <;> dsimp
      · linear_combination h1 - h4
      · linear_combination h2 - h5
      · linear_combination h3 - h6
    apply Set.Subset.antisymm _ hsub
    rintro q ⟨t, rfl⟩
    refine ⟨(t - t0) / (t1 - t0), ?_⟩
    have hsub_ne : t1 - t0 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht01)
    have h1 := congrArg Prod.fst ht0
    have h2 := congrArg (fun u => u.2.1) ht0
    have h3 := congrArg (fun u => u.2.2) ht0
    simp only [Line3.point, zero_mul, add_zero] at h1 h2 h3
    dsimp [Line3.point]
    rw [hv2_eq]
    ext <;> dsimp
    · rw [← h1]; field_simp [hsub_ne]; ring
    · rw [← h2]; field_simp [hsub_ne]; ring
    · rw [← h3]; field_simp [hsub_ne]; ring
  let offPt (pair : Line3 K × Line3 K) : Pt3 K :=
    if h : pair.1 ∈ Lset ∧ pair.2 ∈ Lset ∧ pair.1 ≠ pair.2 then
      Classical.choose (hex_off pair.1 h.1 pair.2 h.2.1 h.2.2)
    else (0, 0, 0)
  let crossNormal (pair : Line3 K × Line3 K) : Pt3 K :=
    let w1 := pair.1.v
    let q := offPt pair
    let w2 := (q.1 - pair.1.p0.1, q.2.1 - pair.1.p0.2.1, q.2.2 - pair.1.p0.2.2)
    (w1.2.1 * w2.2.2 - w1.2.2 * w2.2.1,
     w1.2.2 * w2.1 - w1.1 * w2.2.2,
     w1.1 * w2.2.1 - w1.2.1 * w2.1)
  have hcross_ne : ∀ pair ∈ (Lset ×ˢ Lset).filter (fun z => z.1 ≠ z.2),
      crossNormal pair ≠ (0, 0, 0) := by
    rintro ⟨L₁, L₂⟩ hpair h0
    rcases Finset.mem_filter.mp hpair with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
    have hcond : L₁ ∈ Lset ∧ L₂ ∈ Lset ∧ L₁ ≠ L₂ := ⟨h₁, h₂, hne⟩
    have hq_spec := Classical.choose_spec (hex_off L₁ h₁ L₂ h₂ hne)
    set q := offPt (L₁, L₂)
    have hq_not : q ∉ L₁.pts := by simpa [q, offPt, hcond] using hq_spec.2
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun u => u.2.1) h0
    have h3 := congrArg (fun u => u.2.2) h0
    dsimp [crossNormal] at h1 h2 h3
    -- w1 × w2 = 0 with w1 ≠ 0 implies w2 = t * w1, contradicting q ∉ L₁.pts!
    apply hq_not
    by_cases hv1 : L₁.v.1 ≠ 0
    · refine ⟨(q.1 - L₁.p0.1) / L₁.v.1, ?_⟩
      dsimp [Line3.point]
      ext <;> dsimp
      · field_simp [hv1]; ring
      · field_simp [hv1]; linear_combination -h3
      · field_simp [hv1]; linear_combination h2
    · push Not at hv1
      by_cases hv2 : L₁.v.2.1 ≠ 0
      · refine ⟨(q.2.1 - L₁.p0.2.1) / L₁.v.2.1, ?_⟩
        dsimp [Line3.point]
        ext <;> dsimp
        · rw [hv1, mul_zero, add_zero]
          rw [hv1, zero_mul, zero_sub, neg_eq_zero] at h3
          have := (mul_eq_zero.mp h3).resolve_left hv2
          linear_combination -this
        · field_simp [hv2]; ring
        · field_simp [hv2]; linear_combination -h1
      · push Not at hv2
        have hv3 : L₁.v.2.2 ≠ 0 := fun hv3 => L₁.v_ne (by ext <;> assumption)
        refine ⟨(q.2.2 - L₁.p0.2.2) / L₁.v.2.2, ?_⟩
        dsimp [Line3.point]
        ext <;> dsimp
        · rw [hv1, mul_zero, add_zero]
          rw [hv1, zero_mul, sub_zero] at h2
          have := (mul_eq_zero.mp h2).resolve_left hv3
          linear_combination -this
        · rw [hv2, mul_zero, add_zero]
          rw [hv2, zero_mul, zero_sub, neg_eq_zero] at h1
          have := (mul_eq_zero.mp h1).resolve_left hv3
          linear_combination -this
        · field_simp [hv3]; ring
  let avoidPairs : Finset (Poly2 K) :=
    ((Lset ×ˢ Lset).filter (fun z => z.1 ≠ z.2)).image (fun pair =>
      let n := crossNormal pair
      MvPolynomial.C n.1 * MvPolynomial.X 0 + MvPolynomial.C n.2.1 + MvPolynomial.C n.2.2 * MvPolynomial.X 1)
  have havoidPairs_ne : ∀ P ∈ avoidPairs, P ≠ 0 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨pair, hpair, rfl⟩
    intro h0
    have hn := hcross_ne pair hpair
    have h00 := congrArg (MvPolynomial.eval ![0, 0]) h0
    have h10 := congrArg (MvPolynomial.eval ![1, 0]) h0
    have h01 := congrArg (MvPolynomial.eval ![0, 1]) h0
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add, map_zero] at h00 h10 h01
    rw [h00, add_zero] at h10
    rw [h00, zero_add] at h01
    exact hn (by ext <;> dsimp <;> assumption)
  let avoidAll : Poly2 K := ∏ P ∈ (avoidDir ∪ avoidPairs), P
  have havoidAll_ne : avoidAll ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro P hP
    rcases Finset.mem_union.mp hP with h1 | h2
    · exact havoidDir_ne P h1
    · exact havoidPairs_ne P h2
  obtain ⟨a, b, hav, c, hc, hnd_f, hlc_f⟩ :=
    exists_shearY_leadingCoeff_const_avoid f hf_ne avoidAll havoidAll_ne
  have hav_mem : ∀ P ∈ avoidDir ∪ avoidPairs, MvPolynomial.eval ![a, b] P ≠ 0 := by
    intro P hP h0
    apply hav
    dsimp [avoidAll]
    rw [map_prod]
    exact Finset.prod_eq_zero hP h0
  let e := shearYEquiv a b
  let f' := shearY a b f
  let g' := shearY a b g
  have hf'_irr : Irreducible f' := irreducible_map_algEquiv e hf_irr
  have hndvd' : ¬ f' ∣ g' := fun hd => hndvd (dvd_of_map_algEquiv_dvd e hd)
  have hres_ne : Polynomial.resultant (toPolyY K f') (toPolyY K g') ≠ 0 :=
    resultant_toPolyY_ne_zero_of_irreducible hf'_irr hndvd' hc hlc_f
  let R : Poly2 K := Polynomial.resultant (toPolyY K f') (toPolyY K g')
  have hR_deg : R.totalDegree ≤ f.totalDegree * g.totalDegree :=
    totalDegree_resultant_toPolyY_le_of_const_lc f' g' f.totalDegree g.totalDegree c hc hnd_f hlc_f
      (totalDegree_shearY a b f).le (totalDegree_shearY a b g).le
  -- Project each line L ∈ Lset via (x, y, z) ↦ (x - a*y, z - b*y)
  let p2 (L : Line3 K) : K × K := (L.p0.1 - a * L.p0.2.1, L.p0.2.2 - b * L.p0.2.1)
  let v2 (L : Line3 K) : K × K := (L.v.1 - a * L.v.2.1, L.v.2.2 - b * L.v.2.1)
  have hv2_ne : ∀ L ∈ Lset, v2 L ≠ (0, 0) := by
    intro L hL h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp [v2] at h1 h2
    by_cases hv2 : L.v.2.1 = 0
    · rw [hv2, mul_zero, sub_zero] at h1 h2
      exact L.v_ne (by ext <;> assumption)
    · have hmem : MvPolynomial.C L.v.1 - MvPolynomial.C L.v.2.1 * MvPolynomial.X 0 ∈ avoidDir ∪ avoidPairs :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hv2⟩, rfl⟩)
      have hne := hav_mem _ hmem
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero] at hne
      apply hne
      linear_combination h1
  have hvan2 : ∀ L ∈ Lset, ∀ t : K,
      MvPolynomial.eval ![(p2 L).1 + t * (v2 L).1, (p2 L).2 + t * (v2 L).2] R = 0 := by
    intro L hL t
    have hfv : eval3 f (L.point t) = 0 := (Line3.restrict_eq_zero_iff_forall L f).mp (hfvan L hL) t
    have hgv : eval3 g (L.point t) = 0 := (Line3.restrict_eq_zero_iff_forall L g).mp (hgvan L hL) t
    have hf_deg_pos : 0 < f.totalDegree := by
      by_contra h0
      have hd0 : f.totalDegree = 0 := by omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      apply hf_irr.not_isUnit
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr (fun h => hf_ne (by rw [hC, h, map_zero]))).map MvPolynomial.C
    have hpt : ((p2 L).1 + t * (v2 L).1 + a * (L.p0.2.1 + t * L.v.2.1),
        L.p0.2.1 + t * L.v.2.1,
        (p2 L).2 + t * (v2 L).2 + b * (L.p0.2.1 + t * L.v.2.1)) = L.point t := by
      dsimp [p2, v2, Line3.point]
      ext <;> dsimp <;> ring
    have hf'0 : eval3 f' ((p2 L).1 + t * (v2 L).1, L.p0.2.1 + t * L.v.2.1, (p2 L).2 + t * (v2 L).2) = 0 := by
      dsimp [f']
      rw [eval3_shearY, hpt]
      exact hfv
    have hg'0 : eval3 g' ((p2 L).1 + t * (v2 L).1, L.p0.2.1 + t * L.v.2.1, (p2 L).2 + t * (v2 L).2) = 0 := by
      dsimp [g']
      rw [eval3_shearY, hpt]
      exact hgv
    exact eval_resultant_toPolyY_eq_zero_of_common_root f' g'
      ((p2 L).1 + t * (v2 L).1) (L.p0.2.1 + t * L.v.2.1) ((p2 L).2 + t * (v2 L).2)
      hf'0 hg'0 (Or.inl (by dsimp [f']; rw [hnd_f]; omega))
  have hdist2 : ∀ L₁ ∈ Lset, ∀ L₂ ∈ Lset, L₁ ≠ L₂ →
      ({q : K × K | ∃ t : K, (p2 L₁).1 + t * (v2 L₁).1 = q.1 ∧ (p2 L₁).2 + t * (v2 L₁).2 = q.2} : Set _) ≠
      {q : K × K | ∃ t : K, (p2 L₂).1 + t * (v2 L₂).1 = q.1 ∧ (p2 L₂).2 + t * (v2 L₂).2 = q.2} := by
    intro L₁ h₁ L₂ h₂ hne heq
    have hcond : L₁ ∈ Lset ∧ L₂ ∈ Lset ∧ L₁ ≠ L₂ := ⟨h₁, h₂, hne⟩
    have hq_spec := Classical.choose_spec (hex_off L₁ h₁ L₂ h₂ hne)
    set q := offPt (L₁, L₂)
    have hq_in2 : q ∈ L₂.pts := by simpa [q, offPt, hcond] using hq_spec.1
    rcases hq_in2 with ⟨t₂, ht₂⟩
    have hproj_in2 : (q.1 - a * q.2.1, q.2.2 - b * q.2.1) ∈
        {r : K × K | ∃ t : K, (p2 L₂).1 + t * (v2 L₂).1 = r.1 ∧ (p2 L₂).2 + t * (v2 L₂).2 = r.2} := by
      refine ⟨t₂, ?_, ?_⟩
      · rw [← ht₂]; dsimp [p2, v2, Line3.point]; ring
      · rw [← ht₂]; dsimp [p2, v2, Line3.point]; ring
    rw [← heq] at hproj_in2
    rcases hproj_in2 with ⟨t₁, h1, h2⟩
    -- Then q - L₁.p0 = t₁ * L₁.v + (q.2.1 - (L₁.p0.2.1 + t₁ * L₁.v.2.1)) * (a, 1, b),
    -- so crossNormal (L₁, L₂) · (a, 1, b) = 0, contradicting hav_mem!
    have hmem : (MvPolynomial.C (crossNormal (L₁, L₂)).1 * MvPolynomial.X 0 +
        MvPolynomial.C (crossNormal (L₁, L₂)).2.1 +
        MvPolynomial.C (crossNormal (L₁, L₂)).2.2 * MvPolynomial.X 1) ∈ avoidDir ∪ avoidPairs :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(L₁, L₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hne⟩, rfl⟩)
    have hne_pair := hav_mem _ hmem
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hne_pair
    dsimp [crossNormal, p2, v2] at hne_pair h1 h2
    -- Note (q.1 - L₁.p0.1) = t₁ * L₁.v.1 + s * a and (q.2.2 - L₁.p0.2.2) = t₁ * L₁.v.2.2 + s * b
    -- where s = q.2.1 - L₁.p0.2.1 - t₁ * L₁.v.2.1. If s = 0 then q ∈ L₁.pts, contradiction!
    set s := q.2.1 - L₁.p0.2.1 - t₁ * L₁.v.2.1
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hq_not : q ∉ L₁.pts := by simpa [q, offPt, hcond] using hq_spec.2
      apply hq_not
      refine ⟨t₁, ?_⟩
      dsimp [Line3.point]
      ext <;> dsimp
      · linear_combination h1 - a * hs0
      · linear_combination -hs0
      · linear_combination h2 - b * hs0
    have hdot : s * ((L₁.v.2.1 * (q.2.2 - L₁.p0.2.2) - L₁.v.2.2 * (q.2.1 - L₁.p0.2.1)) * a +
        (L₁.v.2.2 * (q.1 - L₁.p0.1) - L₁.v.1 * (q.2.2 - L₁.p0.2.2)) +
        (L₁.v.1 * (q.2.1 - L₁.p0.2.1) - L₁.v.2.1 * (q.1 - L₁.p0.1)) * b) = 0 := by
      have hx : q.1 - L₁.p0.1 = t₁ * L₁.v.1 + s * a := by dsimp [s]; linear_combination -h1
      have hy : q.2.1 - L₁.p0.2.1 = t₁ * L₁.v.2.1 + s := by dsimp [s]; ring
      have hz : q.2.2 - L₁.p0.2.2 = t₁ * L₁.v.2.2 + s * b := by dsimp [s]; linear_combination -h2
      rw [hx, hy, hz]
      ring
    exact hne_pair ((mul_eq_zero.mp hdot).resolve_left hs_ne)
  exact (card_lines2_le_totalDegree R hres_ne (Line3 K) Lset p2 v2 hv2_ne hdist2 hvan2).trans hR_deg

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

