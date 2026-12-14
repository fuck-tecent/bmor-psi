import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
section

/-!
# Eliminating a variable or a coefficient field

* `eliminate_root`: suppose that `A(x,Y)` is not the zero polynomial and has
  root `y`. Then `Q(x,y)` is a root of some `R(x,T)` with the same nondegeneracy.
  We quantify the cost, which importantly does not charge coefficient-field degree
  to polynomial degree.
* `eliminate_coeff`: `Q(x)`, for `Q` with coefficients algebraic, satisfies
  an integer equation in the same sense. This time coefficient-field degree
  contributes to degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Elim

open MvPolynomial

variable {ι κ : Type*}

def snoc {X : Type*} (x : ι → X) (y : X) : Option ι → X := fun i ↦ i.elim y x

section Eval

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Partial evaluation at x, leaving the last variable free. -/
def atTuple (x : ι → K) : MvPolynomial (Option ι) R →ₐ[R] Polynomial K :=
  aeval (snoc (Polynomial.C ∘ x) Polynomial.X)

/-- `y` is a root of `A(x,Y)`, with the specialized polynomial nonzero. -/
def Holds (x : ι → K) (A : MvPolynomial (Option ι) R) (y : K) : Prop :=
  atTuple x A ≠ 0 ∧ (atTuple x A).IsRoot y

variable (x : ι → K) (f : MvPolynomial (Option ι) R)

lemma atTuple_eq_map :
    atTuple x f = (optionEquivLeft R ι f).map (aeval x).toRingHom := by
  suffices atTuple x = (Polynomial.mapAlgHom (aeval x)).comp (optionEquivLeft R ι).toAlgHom
    from DFunLike.congr_fun this f
  apply algHom_ext
  rintro (_|i) <;> simp [atTuple, snoc]

lemma coeff_atTuple (i : ℕ) :
    (atTuple x f).coeff i = aeval x ((optionEquivLeft R ι f).coeff i) := by
  rw [atTuple_eq_map, Polynomial.coeff_map]; rfl

lemma natDegree_atTuple :
    (atTuple x f).natDegree ≤ f.totalDegree := by
  rw [atTuple_eq_map]
  refine Polynomial.natDegree_map_le.trans ?_
  rw [natDegree_optionEquivLeft]
  exact degreeOf_le_totalDegree _ _

lemma eval_atTuple (y : K) :
    (atTuple x f).eval y = aeval (snoc x y) f := by
  let φ := (Polynomial.aeval (R := K) y).restrictScalars R
  change φ (atTuple x f) = _
  rw [atTuple, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  cases i <;> simp [snoc, φ]

lemma atTuple_rename (r : ι → κ) (z : κ → K) :
    atTuple z (rename (Option.map r) f) = atTuple (z ∘ r) f := by
  rw [atTuple, aeval_rename, atTuple]
  congr 2
  funext i
  cases i <;> rfl

lemma atTuple_rename_some (g : MvPolynomial ι R) :
    atTuple x (rename some g) = Polynomial.C (aeval x g) := by
  rw [atTuple, aeval_rename]
  let φ := IsScalarTower.toAlgHom R K (Polynomial K)
  change _ = φ (aeval x g)
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

lemma holds_rename (r : ι → κ) (z : κ → K) (y : K) :
    Holds z (rename (Option.map r) f) y ↔ Holds (z ∘ r) f y := by
  rw [Holds, atTuple_rename]; rfl

lemma atTuple_map (S : Type*) [CommRing S] [Algebra R S] [Algebra S K]
    [IsScalarTower R S K] :
    atTuple x (map (algebraMap R S) f) = atTuple x f :=
  aeval_map_algebraMap ..

lemma holds_embed {L : Type*} [Field L] [Algebra R L] (σ : K →ₐ[R] L) (y : K) :
    Holds (σ ∘ x) f (σ y) ↔ Holds x f y := by
  have he : atTuple (σ ∘ x) f = (atTuple x f).map σ.toRingHom := by
    ext i
    rw [coeff_atTuple, Polynomial.coeff_map, coeff_atTuple, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
    rfl
  change Holds _ _ (σ.toRingHom y) ↔ _
  rw [Holds, he, Polynomial.IsRoot, Polynomial.eval_map_apply σ.toRingHom y]
  simp [Holds, Polynomial.IsRoot]

lemma exists_holds_of_ring {y : K}
    (hy : IsAlgebraic (Algebra.adjoin R (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) R, Holds x A y := by
  let B := Algebra.adjoin R (Set.range x)
  obtain ⟨p, hp, h⟩ := hy
  have hl : p.map (algebraMap B K) ∈ Polynomial.lifts (aeval (R := R) x).toRingHom := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦ ?_
    rw [Polynomial.coeff_map]
    have hm : algebraMap B K (p.coeff i) ∈ (aeval (R := R) x).range := by
      rw [aeval_range]
      exact (p.coeff i).property
    exact hm
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hl
  refine ⟨(optionEquivLeft R ι).symm q, ?_⟩
  rw [Holds, atTuple_eq_map, AlgEquiv.apply_symm_apply, hq, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]
  refine ⟨?_, h⟩
  rw [Ne, Polynomial.map_eq_zero_iff (show Function.Injective (algebraMap B K)
    from Subtype.val_injective)]
  exact hp

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma exists_holds {F : Type*} [Field F] [Algebra F K] {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin F (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) F, Holds x A y :=
  exists_holds_of_ring x (hy.restrictScalars _)

end Eval

/-! ## Resultant -/

/-- Resultant in the last variable; the degrees are supplied as parameters. -/
def resultant {F : Type*} [CommRing F] (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    MvPolynomial ι F :=
  Polynomial.resultant (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n

lemma aeval_resultant {F K : Type*} [CommRing F] [Field K] [Algebra F K]
    (x : ι → K) (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    aeval x (resultant m n f g) =
      Polynomial.resultant (atTuple x f) (atTuple x g) m n := by
  rw [atTuple_eq_map, atTuple_eq_map, Polynomial.resultant_map_map]
  rfl

private lemma sylvester_induction {R : Type*} [Semiring R] {p : R → Prop}
    {f g : Polynomial R} {m n : ℕ}
    (pz : p 0) (pf : ∀ k, p (f.coeff k)) (pg : ∀ k, p (g.coeff k))
    (i j : Fin (m + n)) : p (Polynomial.sylvester f g m n i j) := by
  induction j using Fin.addCases
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply pg
    · exact pz
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply pf
    · exact pz

open Real
variable {F K : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

lemma mvSize_resultant [Finite ι] {f g : MvPolynomial (Option ι) F} {d e e' h h' : ℝ}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) (m n : ℕ) :
    MvSize ((m + n) * d) (e * e')
      (((m : ℝ) + n)^2 + (m + n) * (Nat.card ι * d + (h + h'))) (resultant m n f g) := by
  let x := Sum.elim f.coeff g.coeff
  have hx := finiteRange_sumElim (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hf.deg
  let A := Polynomial.sylvester (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n
  have hdA : ∀ i j, (A i j).totalDegree ≤ d :=
    sylvester_induction (p := fun a ↦ totalDegree a ≤ d)
      (by simpa) (fun k ↦ (hf.optionCoeff k).deg) (fun k ↦ (hg.optionCoeff k).deg)
  have hxA : ∀ i j k, coeff k (A i j) ∈ insert 0 (Set.range x) := by
    refine sylvester_induction (p := fun a ↦ ∀ k, coeff k a ∈ insert 0 (Set.range x))
      (by simp) ?_ ?_
    · exact fun _ _ ↦ .inr ⟨.inl _, (optionEquivLeft_coeff_coeff ..).symm⟩
    · exact fun _ _ ↦ .inr ⟨.inr _, (optionEquivLeft_coeff_coeff ..).symm⟩
  have b := mvSize_det hx hd hdA hxA
  rw [Fintype.card_fin, Nat.cast_add] at b
  refine b.mono le_rfl ?_ ?_
  · refine (Nat.cast_le.mpr (jointDegree_sumElim_le ..)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hf.extDeg)
  · gcongr
    exact (affineHeight_sumElim_le (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)).trans
      (add_le_add hf.height hg.height)

variable [Finite ι] {d e h : ℝ}

omit [Finite ι] in
lemma var_sub {Q : MvPolynomial ι F} (hQ : MvSize d e h Q) (hd : 1 ≤ d)
    (hh : 1 ≤ h) (i : ι) :
    MvSize d e (2 * h) (X i - Q) := by
  refine (((MvSize.var i).mono hd le_rfl le_rfl).sub hQ).mono le_rfl (one_mul _).le ?_
  have : log 2 ≤ 2 - 1 := log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma resultant_cost {s c : ℝ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * d) (hc : c ≤ d) :
    s * d ≤ d ^ 6 ∧ s ^ 2 + s * (c * d + (h + 2 * h)) ≤ d ^ 6 * h := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hs' : s ≤ d ^ 2 := by
    rw [sq]
    exact hs.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hd2 : 3 ≤ d ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hd 2)
  constructor
  · refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hd1 (by decide)
  have hu : c * d ≤ d ^ 2 * h :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) hh)
  have hv : h + 2 * h ≤ d ^ 2 * h := by
    rw [show h + 2 * h = 3 * h by ring]
    gcongr
  calc
    _ ≤ (d ^ 2)^2 * h + d ^ 2 * (d ^ 2 * h + d ^ 2 * h) := add_le_add
      ((pow_le_pow_left₀ hs0 hs' 2).trans (le_mul_of_one_le_right (by positivity) hh))
      ((mul_le_mul_of_nonneg_left (add_le_add hu hv) hs0).trans
        (mul_le_mul_of_nonneg_right hs' (by positivity)))
    _ = 3 * (d ^ 4 * h) := by ring
    _ ≤ d ^ 2 * (d ^ 4 * h) := by gcongr
    _ = _ := by ring

private lemma card_le (hd : Nat.card ι + (2 : ℝ) ≤ d) : Nat.card (Option ι) ≤ d := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    ← Nat.card_eq_fintype_card]
  exact (add_le_add le_rfl one_le_two).trans hd

section Root

variable [Field K] [Algebra F K]

omit [Finite ι] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
private lemma holds_resultant [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    {f g : MvPolynomial (Option (Option ι)) F}
    (hf : f = rename (Option.map some) A)
    (hg : g = X (some none) - rename (Option.map some) Q) :
    Holds x (resultant (atTuple x A).natDegree g.totalDegree f g)
      (aeval (snoc x y) Q) := by
  classical
  let p := atTuple x A
  let R := resultant p.natDegree g.totalDegree f g
  have hp : p ≠ 0 := hy.1
  have test (t : K) :
      (atTuple x R).eval t = 0 ↔ ∃ z ∈ p.roots, t = aeval (snoc x z) Q := by
    have hf' : atTuple (snoc x t) f = p := by rw [hf, atTuple_rename]; rfl
    have hg' (z) : (atTuple (snoc x t) g).eval z = t - aeval (snoc x z) Q := by
      rw [eval_atTuple, hg, map_sub, aeval_X, aeval_rename]
      have he : snoc (snoc x t) z ∘ (Option.map some) = snoc x z :=
        funext (by rintro (_ | i) <;> rfl)
      rw [he]
      rfl
    unfold R
    rw [eval_atTuple, aeval_resultant, hf',
      Polynomial.resultant_eq_prod_eval _ _ _ (natDegree_atTuple _ _) (IsAlgClosed.splits _),
      mul_eq_zero_iff_left (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)),
      Multiset.prod_eq_zero_iff, Multiset.mem_map]
    simp only [hg', sub_eq_zero]
  constructor
  · change atTuple x R ≠ 0
    obtain ⟨t, ht⟩ := (p.roots.toFinset.finite_toSet.image
      (fun z ↦ aeval (snoc x z) Q)).exists_notMem
    intro h
    obtain ⟨z, hz, he⟩ := (test t).mp (by rw [h, Polynomial.eval_zero])
    exact ht ⟨z, Multiset.mem_toFinset.mpr hz, he.symm⟩
  · exact (test _).mpr ⟨y, (Polynomial.mem_roots hp).mpr hy.2, rfl⟩

private lemma eliminate_root_aux [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  have hin := Option.map_injective (@Option.some_injective ι)
  let g := X (some none) - rename (Option.map some) Q
  have hg : MvSize d e (2 * h) g :=
    var_sub (hQ.rename hin) (one_le_two.trans hd2) hh _
  have hs : (atTuple x A).natDegree + (g.totalDegree : ℝ) ≤ 2 * d := by
    rw [two_mul]
    exact add_le_add ((Nat.cast_le.mpr (natDegree_atTuple ..)).trans hA.deg) hg.deg
  have hc := card_le hd
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hs hc
  refine ⟨_, (mvSize_resultant (hA.rename hin) hg ..).mono hd' ?_ hh', holds_resultant hy rfl rfl⟩
  rw [← sq]
  exact pow_le_pow_right₀ he (by decide)

/-- Eliminate a root choice. Degree, coefficient-field degree grow by
fixed powers, and height by a fixed power-of-degree factor. -/
lemma eliminate_root {A Q : MvPolynomial (Option ι) F} {x : ι → K} {y : K}
    (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  let σ := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  obtain ⟨R, hb, hR⟩ := eliminate_root_aux ((holds_embed _ _ σ _).mpr hy) hd he hh hA hQ
  refine ⟨R, hb, (holds_embed _ _ σ _).mp ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval,
    show (fun i ↦ σ (snoc x y i)) = snoc (σ ∘ x) (σ y) from
      funext (by rintro (_ | i) <;> rfl)]
  exact hR

end Root

/-! ## Norm -/

omit [Finite ι] [Algebra.IsAlgebraic ℚ F] in
/-- Norm polynomial: product of all conjugates. -/
lemma exists_norm_poly [Normal ℚ F] (f : MvPolynomial ι F) :
    ∃ R : MvPolynomial ι ℚ, ∃ s : Finset (MvPolynomial ι F),
      s.card = jointDegree f.coeff ∧
      (∀ g, g ∈ s ↔ ∃ σ : Gal(F/ℚ), map (σ : F →+* F) f = g) ∧
      map (algebraMap ℚ F) R = ∏ g ∈ s, g := by
  have : IsGalois ℚ F := ⟨⟩
  let t := Set.range (fun σ : Gal(F/ℚ) ↦ map (σ : F →+* F) f)
  have ht : t.ncard = jointDegree f.coeff := by
    rw [← ncard_conjugateTuples]
    refine Set.ncard_congr (fun g _ ↦ g.coeff) ?_ ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      exact ⟨σ, funext fun i ↦ (coeff_map (σ : F →+* F) f i).symm⟩
    · intro a b _ _ h
      exact MvPolynomial.ext a b (congrFun h)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, funext fun _ ↦ coeff_map ..⟩
  have ht' : t.Finite := Set.finite_of_ncard_pos
    (by rw [ht]; exact jointDegree_pos (finiteRange_mvCoeff f))
  let s := ht'.toFinset
  have hs (σ : Gal(F/ℚ)) (g) (hg : g ∈ s) : map (σ : F →+* F) g ∈ s := by
    rw [Set.Finite.mem_toFinset] at hg ⊢
    obtain ⟨τ, rfl⟩ := hg
    exact ⟨σ * τ, (map_map (τ : F →+* F) (σ : F →+* F) f).symm⟩
  let N := ∏ g ∈ s, g
  have hN (σ : Gal(F/ℚ)) : map (σ : F →+* F) N = N := by
    unfold N
    rw [map_prod]
    refine Finset.prod_bij' (fun g _ ↦ map (σ : F →+* F) g)
      (fun g _ ↦ map (σ.symm : F →+* F) g) (hs _) (hs _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.symm_apply_apply _
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.apply_symm_apply _
  have hm : N ∈ (map (algebraMap ℚ F)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
    calc
      _ = coeff i (map (σ : F →+* F) N) := (coeff_map ..).symm
      _ = _ := by rw [hN]
  obtain ⟨R, hR⟩ := hm
  rw [Set.ncard_eq_toFinset_card t ht'] at ht
  exact ⟨R, s, ht, fun _ ↦ Set.Finite.mem_toFinset _, hR⟩

variable [Field K] [CharZero K]

omit [Finite ι] in
private lemma holds_clear {x : ι → K} {y : K} {f : MvPolynomial (Option ι) ℚ}
    (hf : Holds x f y)
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ R, IntMvSize d h R ∧ Holds x R y := by
  obtain ⟨D, hD, -, R, hb, hR⟩ := intMvSize_clear hd hh
  refine ⟨R, hb, ?_⟩
  have ha : atTuple x R = D * atTuple x f := by
    change map (algebraMap ℤ ℚ) R = _ at hR
    rw [← atTuple_map x R ℚ, hR, map_mul, map_natCast, map_natCast]
  rw [Holds, ha]
  constructor
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hf.1
  · rw [Polynomial.IsRoot, Polynomial.eval_mul, hf.2, mul_zero]

omit [Algebra.IsAlgebraic ℚ F] in
private lemma eliminate_coeff_aux [Normal ℚ F] [Algebra F K]
    {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  let f := X none - rename some Q
  have hf : MvSize d d (2 * h) f :=
    var_sub (hQ.rename (Option.some_injective _)) (one_le_two.trans hd2) hh _
  obtain ⟨R, s, hc, hs, he⟩ := exists_norm_poly f
  have hmem : f ∈ s := (hs f).mpr ⟨1, map_id f⟩
  have hr : Holds x R (aeval x Q) := by
    have spec (P : MvPolynomial ι F) :
        atTuple x (X none - rename some P) = Polynomial.X - Polynomial.C (aeval x P) := by
      rw [map_sub, atTuple_rename_some, atTuple, aeval_X]
      rfl
    rw [Holds, ← atTuple_map x R F, he, map_prod]
    constructor
    · refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
      obtain ⟨σ, rfl⟩ := (hs g).mp hg
      unfold f
      rw [map_sub, map_X, map_rename, spec]
      exact Polynomial.X_sub_C_ne_zero _
    · rw [Polynomial.IsRoot, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hmem ?_
      rw [spec Q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hb (g) (hg : g ∈ s) : MvSize d d (h + 2 * h) g := by
    obtain ⟨σ, rfl⟩ := (hs g).mp hg
    exact ((mvSize_map_iff _).mpr hf).mono le_rfl le_rfl (le_add_of_nonneg_left (by positivity))
  have hx : s.card ≤ 2 * d := by
    rw [hc]
    exact hf.extDeg.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hx (card_le hd)
  refine holds_clear hr ?_ ?_
  · rw [← totalDegree_map_of_injective (algebraMap ℚ F).injective R, he]
    exact (cast_totalDegree_prod_le (fun g hg ↦ (hb g hg).deg)).trans hd'
  · have eqm : affineHeight (map (algebraMap ℚ F) R).coeff = affineHeight R.coeff := by
      simp_rw [coeff_map, affineHeight_map]
    rw [← eqm, he]
    exact (affineHeight_mvCoeff_prod_le' (fun g hg ↦ (hb g hg).deg)
      (fun g hg ↦ (hb g hg).height)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hh')

/-- Eliminate algebraic coefficients by taking a norm. No algebraic closure
assumption is made on either the coefficient field or the ambient field. -/
lemma eliminate_coeff [Algebra F K] {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  let E := AlgebraicClosure F
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans (S := F) ..
  have : IsAlgClosure ℚ E := ⟨inferInstance, this⟩
  let v : E →ₐ[F] L := IsAlgClosed.lift
  let := v.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun z ↦ (v.commutes z).symm)
  let σ := IsScalarTower.toAlgHom F K L
  obtain ⟨R, hb, hR⟩ := eliminate_coeff_aux (σ ∘ x) hd hh
    ((mvSize_map_iff (algebraMap F E)).mpr hQ)
  refine ⟨R, hb, (holds_embed _ _ (σ.restrictScalars ℤ) _).mp ?_⟩
  change Holds (σ ∘ x) R (σ _)
  rw [← AlgHom.comp_apply, comp_aeval]
  rwa [aeval_map_algebraMap] at hR

end OAI.NumberTheory.Transcendence.Arith.Elim

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
section

/-!
# Diophantine transfer and fixed degrees

* Pay fixed powers in degrees and a fixed degree-polynomial factor in height
  to eliminate any fixed number of successive root choices. The bound
  on absolute log size of nonzero values then grows by a constant factor.
* Similar transfer from integer coefficients, paying also with number field degree.
* First application: finite-type measures. (Later also used for growing degrees.)
-/

section

namespace OAI.NumberTheory.Transcendence.Arith.Dioph

open MvPolynomial Real Elim

variable {K ι κ : Type*} [NormedField K]

lemma log2_le : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)

lemma le_log2 : 2⁻¹ ≤ log 2 := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

lemma log2_pos : 0 < log 2 := log_pos one_lt_two

lemma log_bounds {z : K} (hz : z ≠ 0) {B : ℝ} :
    |log ‖z‖| ≤ B ↔ exp (-B) ≤ ‖z‖ ∧ ‖z‖ ≤ exp B := by
  rw [abs_le, le_log_iff_exp_le (norm_pos_iff.mpr hz), log_le_iff_le_exp (norm_pos_iff.mpr hz)]

lemma two_pow_neg_le {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    (2 : ℝ) ^ (-B) ≤ exp (-M) := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp, mul_neg, neg_le_neg_iff]
  exact le_trans (by simp) (mul_le_mul le_log2 h (by positivity) log2_pos.le)

lemma two_pow_le (B : ℝ) (hB : 0 ≤ B) :
    (2 : ℝ) ^ B ≤ exp B := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp]
  exact mul_le_of_le_one_left hB log2_le

lemma le_two_pow_neg (B : ℝ) (hB : 0 ≤ B) :
    exp (-B) ≤ (2 : ℝ) ^ (-B) := by
  rw [exp_neg, rpow_neg zero_le_two]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (two_pow_le B hB)

lemma le_two_pow {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    exp M ≤ (2 : ℝ) ^ B := by
  have q := two_pow_neg_le hM h
  rwa [rpow_neg zero_le_two, exp_neg, inv_le_inv₀ (by positivity) (by positivity)] at q

lemma holds_cost {R : Type*} [CommRing R] [Algebra R K]
    {x : ι → K} {A : MvPolynomial (Option ι) R} {y : K} {M : ℝ}
    (hy : Holds x A y) (hy0 : y ≠ 0) (hM : 1 ≤ M)
    (hb : ∀ j, aeval x ((optionEquivLeft R ι A).coeff j) ≠ 0 →
      |log ‖aeval x ((optionEquivLeft R ι A).coeff j)‖| ≤ M) :
    |log ‖y‖| ≤ 3 * M := by
  simp_rw [← coeff_atTuple] at hb
  exact (abs_log_norm_root_le hy.1 hy.2 hy0 hb).trans (by linarith [log2_le])

def BiInt (x : ι → K) (d h M : ℝ) : Prop :=
  ∀ ⦃f⦄, IntMvSize d h f → aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M

variable [CharZero K]

/-- Bound on absolute log modulus for all nonzero evaluations at the given
degree, coefficient-field degree and height bounds. -/
def Bi (x : ι → K) (d e h M : ℝ) : Prop :=
  ∀ ⦃f : MvPolynomial ι (algebraicClosure ℚ K)⦄, MvSize d e h f →
    aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M

variable {x : ι → K} {d e h M : ℝ}

namespace Bi

lemma mono (hb : Bi x d e h M) {d' e' h' M' : ℝ}
    (hd : d' ≤ d) (he : e' ≤ e) (hh : h' ≤ h) (hM : M ≤ M') :
    Bi x d' e' h' M' :=
  fun {_} hf hne ↦ (hb (hf.mono hd he hh) hne).trans hM

lemma comp (hb : Bi x d e h M) {r : κ → ι} (hr : Function.Injective r) :
    Bi (x ∘ r) d e h M := by
  intro f hf
  rw [← aeval_rename]
  exact hb (hf.rename hr)

lemma of_surj {r : κ → ι} (hr : Function.Surjective r) (hb : Bi (x ∘ r) d e h M) :
    Bi x d e h M := by
  obtain ⟨g, hg⟩ := hr.hasRightInverse
  have := hb.comp hg.injective
  rwa [Function.comp_assoc, hg.id, Function.comp_id] at this

variable [Finite ι]

lemma snoc (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^6) (e^6) (d^6 * h) M)
    {A : MvPolynomial (Option ι) (algebraicClosure ℚ K)}
    (hA : MvSize d e h A) {y : K} (hy : Holds x A y) :
    Bi (snoc x y) d e h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_root hy hd he hh hA hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))

lemma of_int (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : BiInt x (d^6) (d^6 * h) M) :
    Bi x d d h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_coeff x hd hh hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))

end Bi

/-- Successive choices with bounded equations. -/
def Paths (x : ι → K) {s : ℕ} (y : Fin s → K) (d e h : ℝ) : Prop :=
  ∀ i : Fin s, ∃ A : MvPolynomial (Option (ι ⊕ Fin i.val)) (algebraicClosure ℚ K),
    MvSize d e h A ∧
    Holds (Sum.elim x (fun j ↦ y (Fin.castLE i.isLt.le j))) A (y i)

private lemma Bi.shift {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hb : Bi x (d^(12*k)) (e^(12*k)) (d^(12*k) * h) M) :
    Bi x ((d^6)^k) ((e^6)^k) ((d^6)^k * (d^6 * h)) M := by
  rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  exact hb.mono (pow_le_pow_right₀ hd (by omega)) (pow_le_pow_right₀ he (by omega))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by omega)) (by positivity)) le_rfl

private lemma regroup {s : ℕ} {y : Fin (s+1) → K}
    (hb : Bi (snoc (Sum.elim x (fun j ↦ y (Fin.castSucc j))) (y (Fin.last s))) d e h M) :
    Bi (Sum.elim x y) d e h M := by
  let r : Option (ι ⊕ Fin s) → ι ⊕ Fin (s+1) :=
    snoc (Sum.map id Fin.castSucc) (.inr (Fin.last s))
  have hr : Function.Surjective r := by
    rintro (i|j)
    · exact ⟨some (.inl i), rfl⟩
    · induction j using Fin.lastCases
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr _), rfl⟩
  apply Bi.of_surj hr
  convert hb using 1
  funext i
  rcases i with _ | (i | j) <;> rfl

lemma Bi.paths [Finite ι] {s : ℕ} {y : Fin s → K}
    (hy : Paths x y d e h)
    (hd : (Nat.card ι : ℝ) + s + 2 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^(12^s : ℕ)) (e^(12^s : ℕ)) (d^(12^s : ℕ) * h) M) :
    Bi (Sum.elim x y) d e h (3^s * M) := by
  induction s generalizing d e h with
  | zero =>
    have hd' : 1 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)]
    simp only [pow_zero, one_mul, pow_one] at hb ⊢
    have hr : Function.Surjective (Sum.inl : ι → ι ⊕ Fin 0) := by
      rintro (i | j)
      · exact ⟨i, rfl⟩
      · exact Fin.elim0 j
    exact Bi.of_surj hr (hb.mono le_rfl le_rfl
      (le_mul_of_one_le_left (by positivity) hd') le_rfl)
  | succ s ih =>
    have hd' : (Nat.card ι : ℝ) + s + 2 ≤ d := by
      push_cast at hd
      linarith
    have d1 : 1 ≤ d := by
      refine le_trans ?_ hd'
      exact one_le_two.trans (le_add_of_nonneg_left (by positivity))
    have d6 : d ≤ d^6 := le_self_pow₀ d1 (by decide)
    have e6 : e ≤ e^6 := le_self_pow₀ he (by decide)
    have h6 : h ≤ d^6 * h := le_mul_of_one_le_left (by positivity) (d1.trans d6)
    have paths' : Paths x (fun i : Fin s ↦ y i.castSucc) (d^6) (e^6) (d^6 * h) := by
      intro i
      obtain ⟨A, hA, ha⟩ := hy i.castSucc
      exact ⟨A, hA.mono d6 e6 h6, ha⟩
    rw [pow_succ'] at hb
    have hb' := ih paths' (hd'.trans d6) (he.trans e6) (hh.trans h6)
      (hb.shift (by exact Nat.one_le_pow _ _ (by decide)) d1 he hh)
    obtain ⟨A, hA, ha⟩ := hy (Fin.last s)
    rw [pow_succ', mul_assoc]
    exact regroup (Bi.snoc (by simpa [Nat.card_sum, Nat.card_fin] using hd') he hh
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM) hb' hA ha)

lemma paths_of_individual {s : ℕ} {y : Fin s → K}
    (hy : ∀ i, ∃ A : MvPolynomial (Option ι) (algebraicClosure ℚ K),
      MvSize d e h A ∧ Holds x A (y i)) :
    Paths x y d e h := by
  intro i
  obtain ⟨A, hA, ha⟩ := hy i
  exact ⟨_, hA.rename (Option.map_injective Sum.inl_injective), (holds_rename ..).mpr ha⟩

lemma Bi.algebraic [Finite ι] [Finite κ] {y : κ → K}
    (hy : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ K) (Set.range x)) (y j)) :
    ∃ (k : ℕ) (D a : ℝ), 2 ≤ D ∧ 1 ≤ a ∧ ∀ {d e h M : ℝ},
      D ≤ d → D ≤ e → D ≤ h → 1 ≤ M →
      Bi x (d^k) (e^k) (d^k * h) M → Bi y d e h (a * M) := by
  let s := Nat.card κ
  choose A hA using fun j ↦ exists_holds x (hy j)
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j ↦ max ((A j).totalDegree : ℝ)
    (max (jointDegree (A j).coeff : ℝ) (affineHeight (A j).coeff)))).bddAbove
  let D := max C ((Nat.card ι : ℝ) + s + 2)
  have hd₀ : (Nat.card ι : ℝ) + s + 2 ≤ D := le_max_right ..
  have hD : 2 ≤ D := le_trans (le_add_of_nonneg_left (by positivity)) hd₀
  refine ⟨12^s, D, 3^s, hD, one_le_pow₀ (by norm_num), ?_⟩
  intro d e h M hd he hh hM hb
  have hD' := one_le_two.trans hD
  let r : Fin s ≃ κ := (Finite.equivFin κ).symm
  have hp : Paths x (y ∘ r) d e h := by
    refine paths_of_individual fun i ↦ ⟨_, ?_, hA (r i)⟩
    have hc := (hC (Set.mem_range_self (r i))).trans (le_max_left _ ((Nat.card ι : ℝ) + s + 2))
    rw [max_le_iff, max_le_iff] at hc
    exact ⟨hc.1.trans hd, hc.2.1.trans he, hc.2.2.trans hh⟩
  have hz := (Bi.paths hp (hd₀.trans hd) (hD'.trans he) (hD'.trans hh) hM hb).comp
    Sum.inr_injective
  rw [Sum.elim_comp_inr] at hz
  exact Bi.of_surj r.surjective hz

/-! ## Finite generation -/

section
open IntermediateField

lemma finite_generators {F K κ : Type} [Field F] [Field K] [Algebra F K] [Finite κ]
    {s : Set K} {y : κ → K} (hy : ∀ j, IsAlgebraic (adjoin F s) (y j)) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ s) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) := by
  classical
  cases nonempty_fintype κ
  let u : s → K := Subtype.val
  have each (j) : ∃ t : Finset s, IsAlgebraic (adjoin F (u '' t)) (y j) := by
    have h : y j ∈ ((⊥ : IntermediateField F K).adjoinSet (Set.range u)).acl := by
      rw [adjoinSet_bot, Subtype.range_val, mem_acl]
      exact hy j
    simpa only [adjoinSet_bot, mem_acl] using mem_acl_adjoinSet_range.mp h
  choose t ht using each
  let r := Finset.univ.biUnion t
  refine ⟨r, inferInstance, fun i ↦ u i, fun i ↦ i.1.2, fun j ↦ (ht j).mono_base
    (adjoin.mono F _ _ ?_)⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩⟩, rfl⟩

private lemma promote {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F K] [Algebra E K] {A : IntermediateField F K} {B : IntermediateField E K}
    (h : (A : Set K) ⊆ B) {y : K} (hy : IsAlgebraic A y) :
    IsAlgebraic B y :=
  IsAlgebraic.tower_top_of_subalgebra_le
    (show A.toSubalgebra.restrictScalars ℤ ≤ B.toSubalgebra.restrictScalars ℤ from h) hy

lemma promotes_rat {K : Type*} [Field K] [CharZero K]
    {s : Set K} {y : K} (hy : IsAlgebraic (adjoin ℚ s) y) :
    IsAlgebraic (adjoin (algebraicClosure ℚ K) s) y := by
  refine promote ?_ hy
  change adjoin ℚ s ≤ (adjoin (algebraicClosure ℚ K) s).restrictScalars ℚ
  exact adjoin_le_iff.mpr (subset_adjoin (algebraicClosure ℚ K) s)

lemma generators_of_mem {F K κ : Type} [Field F] [Field K] [Algebra F K] [Finite κ]
    {s : Set K} {y : κ → K} (hy : ∀ j, y j ∈ adjoin F s) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ s) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) :=
  finite_generators fun j ↦ isAlgebraic_algebraMap (⟨_, hy j⟩ : adjoin F s)

lemma generators_of_alg_mem {E K κ : Type} (F : Type) [Field E] [Field K] [Field F]
    [Algebra E K] [Algebra F K] [Finite κ]
    {A : IntermediateField E K} {y : κ → K} (hy : ∀ j, y j ∈ algebraicClosure A K) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ A) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) :=
  finite_generators fun j ↦ promote (subset_adjoin F _) (mem_algebraicClosure_iff.mp (hy j))

end

/-! ## Fixed-degree bounds -/

def FixedBi (x : ι → K) : Prop :=
  ∀ d : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → Bi x d d h (C * h)

lemma weight_identity (C b : ℝ) :
    (2 : ℝ) ^ (-C * (1 + b / log 2)) = exp (-(C * (log 2 + b))) := by
  rw [rpow_def_of_pos zero_lt_two]
  congr 1
  field_simp [log2_pos.ne']

lemma finite_int (hx : HasFiniteMeasure x) : HasFiniteIntMeasure x := by
  intro d
  obtain ⟨C, hC, hb⟩ := hx (max d 1)
  refine ⟨2 * C, by positivity, fun H hH f hd hc hne ↦ ?_⟩
  change (2 : ℝ) ≤ H at hH
  have hH' : 0 < H := zero_lt_two.trans_le hH
  have hs : IntMvSize d (log H) f :=
    ⟨Nat.cast_le.mpr hd, fun i ↦ by rw [exp_log hH']; exact hc i⟩
  have lh := log_le_log zero_lt_two hH
  have sz := IntMvSize.mvSize (algebraicClosure ℚ K) hs (log2_pos.le.trans lh)
  have h := hb _
    ((Nat.cast_le.mp sz.deg).trans (le_max_left ..))
    ((Nat.cast_le_one.mp sz.extDeg).trans (le_max_right ..))
  have ev : aeval x (map (Int.castRingHom (algebraicClosure ℚ K)) f) = aeval x f :=
    aeval_map_algebraMap (algebraicClosure ℚ K) x f
  rw [ev, weight_identity] at h
  refine le_trans ?_ (h hne)
  rw [rpow_def_of_pos hH', mul_neg, exp_le_exp, neg_le_neg_iff,
    show log H * (2 * C) = C * (log H + log H) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add lh sz.height) hC.le

lemma FixedBi.finite (hx : FixedBi x) : HasFiniteMeasure x := by
  intro d
  obtain ⟨C, hC, hb⟩ := hx d
  refine ⟨C * 2, by positivity, fun f hd he hne ↦ ?_⟩
  have hp := affineHeight_nonneg f.coeff
  have h := hb (1 + affineHeight f.coeff) (le_add_of_nonneg_right hp)
    ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr he, le_add_of_nonneg_left zero_le_one⟩ hne
  refine le_trans ?_ ((log_bounds hne).mp h).1
  rw [weight_identity, exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [le_log2]) (by positivity)

variable [Finite ι]

omit [CharZero K] in
lemma finite_biInt (hx : HasFiniteIntMeasure x) (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → BiInt x d h (C * h) := by
  obtain ⟨c, _, hc⟩ := hx ⌈d⌉₊
  obtain ⟨A, hA, hu⟩ := norm_aeval_int_le x
  let C := max c (A * d + 1)
  have ha : 0 ≤ A * d := by positivity
  refine ⟨C, le_max_of_le_right (le_add_of_nonneg_left ha), ?_⟩
  intro h hh f hf hne
  rw [log_bounds hne]
  constructor
  · have he : 2 ≤ exp h := le_trans (by linarith) (add_one_le_exp h)
    have l := hc _ he f (Nat.cast_le.mp (hf.deg.trans (Nat.le_ceil d))) hf.coeff hne
    refine le_trans ?_ l
    rw [rpow_def_of_pos (exp_pos h), log_exp, mul_neg, exp_le_exp, neg_le_neg_iff, mul_comm h]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · refine (hu hf.deg hf.coeff).trans (exp_le_exp.mpr ?_)
    calc
      _ ≤ (A * d + 1) * h := by
        rw [add_mul, one_mul]
        exact add_le_add (le_mul_of_one_le_right ha hh) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

lemma fixedBi_int (hx : HasFiniteIntMeasure x) : FixedBi x := by
  intro d
  let D := max d (Nat.card ι + (2 : ℝ))
  have hd : d ≤ D := le_max_left ..
  have hD : 1 ≤ D :=
    le_max_of_le_right (one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h6 : 1 ≤ D^6 := one_le_pow₀ hD
  obtain ⟨C, hC, hb⟩ := finite_biInt hx (D^6) (zero_le_one.trans h6)
  refine ⟨3 * (C * D^6), one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hC h6), fun h hh ↦ ?_⟩
  have h1 := one_le_mul_of_one_le_of_one_le h6 hh
  rw [mul_assoc, mul_assoc]
  exact (Bi.of_int (d := D) (le_max_right ..) hh
    (one_le_mul_of_one_le_of_one_le hC h1) (hb _ h1)).mono hd hd le_rfl le_rfl

lemma fixedBi (hx : HasFiniteMeasure x) : FixedBi x :=
  fixedBi_int (finite_int hx)

omit [Finite ι] in
private lemma fixedBi_scaled (hx : FixedBi x) (d t : ℝ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → Bi x d d (t * h) (C * h) := by
  obtain ⟨C, hC, hb⟩ := hx d
  refine ⟨C * t, one_le_mul_of_one_le_of_one_le hC ht, fun h hh ↦ ?_⟩
  rw [mul_assoc]
  exact hb _ (one_le_mul_of_one_le_of_one_le ht hh)

lemma finite_algebraic [Finite κ] {y : κ → K} (hx : HasFiniteMeasure x)
    (hy : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y := by
  obtain ⟨k, D, a, hd, ha, alg⟩ := Bi.algebraic fun j ↦ promotes_rat (hy j)
  apply FixedBi.finite
  intro d
  let E := max d D
  have hE : D ≤ E := le_max_right ..
  have hD := one_le_two.trans hd
  have hpow : 1 ≤ E^k := one_le_pow₀ (hD.trans hE)
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx) (E^k) (E^k * D)
    (one_le_mul_of_one_le_of_one_le hpow hD)
  refine ⟨a * C, one_le_mul_of_one_le_of_one_le ha hC, fun h hh ↦ ?_⟩
  have h' := hb h hh
  rw [mul_assoc] at h'
  rw [mul_assoc]
  refine (alg hE hE (le_mul_of_one_le_right (by positivity) hh)
    (one_le_mul_of_one_le_of_one_le hC hh) h').mono (le_max_left ..) (le_max_left ..)
    (le_mul_of_one_le_left (by positivity) hD) le_rfl

lemma finite_individual_bi (hx : HasFiniteMeasure x) (m n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ m →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ n ∧ height (f.coeff i) ≤ h) →
      aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ C * h := by
  let N := (m + 1)^Nat.card ι
  let d := max (m : ℝ) ((n^N : ℕ) : ℝ)
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (one_le_pow₀ (by omega))
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx) d N hN
  refine ⟨C, hC, fun h hh f hd hf ↦ hb h hh ?_⟩
  exact (mvSize_individual (N := N) le_rfl hd hf).mono (le_max_left ..) (le_max_right ..) le_rfl

lemma finite_individual (hx : HasFiniteMeasure x) (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ m →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ n ∧ exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖ := by
  obtain ⟨C, hC, hb⟩ := finite_individual_bi hx m n
  refine ⟨C * 2, by positivity, fun H hH f hd hc hne ↦ ?_⟩
  have hh := le_log2.trans (log_le_log zero_lt_two hH)
  have hp := zero_lt_two.trans_le hH
  rw [rpow_def_of_pos hp, mul_neg, mul_comm (log H), mul_assoc]
  exact ((log_bounds hne).mp (hb _ (by linarith) f hd (fun i ↦
    ⟨(hc i).1, ((le_log_iff_exp_le hp).mpr (hc i).2).trans (by linarith)⟩) hne)).1

/-- Fixed-degree bounds after successive choices. -/
lemma finite_paths (hx : HasFiniteMeasure x) (s : ℕ) (d t : ℝ)
    (hd : (Nat.card ι : ℝ) + s + 2 ≤ d) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      ∀ y : Fin s → K, Paths x y d d (t * h) → Bi (Sum.elim x y) d d (t * h) (C * h) := by
  have hd1 : 1 ≤ d := le_trans (one_le_two.trans (le_add_of_nonneg_left (by positivity))) hd
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx)
    (d^(12^s : ℕ)) (d^(12^s : ℕ) * t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) ht)
  refine ⟨3^s * C, by positivity, fun h hh y hy ↦ ?_⟩
  rw [mul_assoc]
  refine Bi.paths hy hd hd1 (one_le_mul_of_one_le_of_one_le ht hh)
    (one_le_mul_of_one_le_of_one_le hC hh) ?_
  rw [← mul_assoc]
  exact hb h hh

lemma finite_box {z : ι → ℂ} (hz : HasFiniteMeasure z) :
    HasFiniteBoxMeasure z := by
  intro m n
  obtain ⟨C, hC, hb⟩ := finite_individual_bi hz m n
  refine ⟨C, by positivity, fun h hh f hf hne ↦ ?_⟩
  rw [neg_mul, ← log_bounds hne]
  exact hb h hh f hf.1 hf.2 hne

private lemma size_box {m n r N : ℕ} {d h : ℝ} {f : MvPolynomial ι qbar}
    (hf : InBox m n h f) (hr : Nat.card ι ≤ r) (hN : (m + 1)^r ≤ N)
    (hd : max (m : ℝ) ((n^N : ℕ) : ℝ) ≤ d) :
    MvSize d d (N * h) f :=
  (mvSize_individual ((Nat.pow_le_pow_right (by omega : 0 < m + 1) hr).trans hN) hf.1 hf.2).mono
    ((le_max_left ..).trans hd) ((le_max_right ..).trans hd) le_rfl

lemma finite_branch {z : ι → ℂ} (hz : HasFiniteMeasure z) :
    HasFiniteBranchMeasure z := by
  intro m n s
  let r := Nat.card ι + s
  let N := (m + 1)^r
  let d := max ((Nat.card ι : ℝ) + s + 2) (max (m : ℝ) ((n^N : ℕ) : ℝ))
  have hd : max (m : ℝ) ((n^N : ℕ) : ℝ) ≤ d := le_max_right ..
  obtain ⟨C, hC, hb⟩ := finite_paths hz s d N (le_max_left ..)
    (Nat.one_le_cast.mpr (one_le_pow₀ (by omega)))
  refine ⟨C, hC, fun h hh y hy ↦ ?_⟩
  have hp : Paths z y d d (N * h) := by
    intro i
    obtain ⟨A, hA, ha⟩ := hy i
    refine ⟨A, size_box (r := r) hA ?_ le_rfl hd, ha⟩
    cases nonempty_fintype ι
    unfold r
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_sum, Nat.card_fin]
    omega
  intro f hf hne
  rw [neg_mul, ← log_bounds hne]
  exact hb h hh y hp (size_box (r := r) hf (by simp [Nat.card_sum, r]) le_rfl hd) hne

lemma assemblyStepFixed : FiniteTransfer where
  hasFiniteMeasure_iff_int := by
    intro K _ _ a ι _ x
    obtain rfl : a = Ring.toIntAlgebra K := Subsingleton.elim _ _
    exact ⟨finite_int, fun hx ↦ (fixedBi_int hx).finite⟩
  individual := finite_individual
  boxes := finite_box
  finiteBranches := finite_branch
  of_algebraic := finite_algebraic
  adjoin := by
    intro K _ _ s hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_mem hy
    exact finite_algebraic (hs ι x hx) ha
  algebraicClosure := by
    intro B K _ _ _ _ F hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_alg_mem ℚ hy
    exact finite_algebraic (hs ι x hx) ha

end OAI.NumberTheory.Transcendence.Arith.Dioph

end
end
