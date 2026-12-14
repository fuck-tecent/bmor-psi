import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part003Factor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part038Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part061NegligibleFieldCost
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part094Span
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part099Mv

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallGenerators
section

/-!
# Small generators

The monomials through degree `m` at a tuple of small integral elements span the field,
provided there are at least as many monomials as the degree of the field. See
`generators` (the spanning conclusion formulated as an invertible matrix of conjugates).
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ : Type*} {m : ℕ}

/-- Columns: chosen monomials. Rows: chosen points. -/
def evalMat {R : Type*} [CommMonoid R] (idx : κ → Mon ι m)
    (z : κ → ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => monoEval (idx j).val (z i)

variable [Finite ι] [Fintype κ] [DecidableEq κ]

lemma exists_evalMat {K : Type*} [Field K] [Infinite K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) :
    ∃ (idx : κ → Mon ι m) (z : κ → ι → K), (evalMat idx z).det ≠ 0 := by
  classical
  obtain ⟨x, _, b, hb⟩ := exists_basis_evalVec (d := m)
    (s := (Set.univ : Set (ι → K))) (by rw [Set.image_univ, span_evalVec])
  let A := Matrix.of fun i => evalVec m (x i)
  have hA : IsUnit A := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    exact (show b = A.row from funext hb) ▸ b.linearIndependent
  rw [← A.rank_of_isUnit hA] at h
  obtain ⟨rows, cols, hdet⟩ := A.exists_submatrix_det_ne_zero h
  exact ⟨cols, x ∘ rows, hdet⟩

lemma grid {K : Type*} [Field K] [CharZero K] (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ f.totalDegree) ∧ eval (fun i => (x i : K)) f ≠ 0 := by
  by_contra! h
  let g := (Finset.range (f.totalDegree + 1)).map (⟨_, Nat.cast_injective⟩ : ℕ ↪ K)
  refine hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ => g) ?_ ?_)
  · simpa [g] using degreeOf_le_totalDegree f
  · intro x hx
    choose y hy he using fun i => Finset.mem_map.mp (hx i)
    rw [← funext he]
    exact h y (fun i => by simpa using hy i)

/-- Given an invertible matrix, we can make the eval determinant nonzero at coordinates
which are small integer linear combinations of columns of the matrix. -/
lemma specialize_evalMat {K : Type*} [Field K] [CharZero K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) (A : Matrix κ κ K) (hA : IsUnit A) :
    ∃ (idx : κ → Mon ι m) (x : ι × κ → ℕ), (∀ i, x i ≤ Fintype.card κ * m) ∧
      IsUnit (evalMat idx fun i t => ∑ j, A i j * x (t, j)) := by
  obtain ⟨idx, z, hz⟩ := exists_evalMat (K := K) h
  let coords i (t : ι) := ∑ j, C (A i j) * X (t, j)
  have deg i t : (coords i t).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  let f := (evalMat idx coords).det
  have degf : f.totalDegree ≤ Fintype.card κ * m := by
    have entry (i j : κ) : ((evalMat idx coords i j).totalDegree : ℝ) ≤ m := by
      apply Nat.cast_le.mpr
      refine (totalDegree_monoEval_le (deg i) _).trans ?_
      rw [mul_one]
      exact (idx j).le
    exact_mod_cast OAI.NumberTheory.Transcendence.Arith.cast_totalDegree_det_le entry
  have ev (x : ι × κ → K) :
      eval x f = (evalMat idx fun i t => ∑ j, A i j * x (t, j)).det := by
    unfold f
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [evalMat, map_monoEval, coords]
  have ne : f ≠ 0 := by
    intro hf
    -- We can prescribe all coordinates.
    choose y hy using fun t => Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun i => z i t)
    have he : (fun i t => ∑ j, A i j * y t j) = z :=
      funext fun i => funext fun t => congrFun (hy t) i
    apply hz
    rw [← he, ← ev (fun p => y p.1 p.2), hf, map_zero]
  obtain ⟨x, hx, hf⟩ := grid f ne
  refine ⟨idx, x, fun i => (hx i).trans degf, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [ev] at hf
  exact isUnit_iff_ne_zero.mpr hf

open NumberField

variable (L : Type*) [Field L] [NumberField L]

/-- Evaluating at conjugates of small integral generators gives a basis.
Assumes enough monomials through degree `m`. -/
lemma generators (h : (Module.finrank ℚ L) ≤ Fintype.card (Mon ι m)) :
    ∃ b : ι → 𝓞 L,
      (∀ t, ∀ v : InfinitePlace L, v (b t : L) ≤ (Module.finrank ℚ L) * (64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)))) ∧
      ∃ (σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)) (idx : Fin (Module.finrank ℚ L) → Mon ι m),
        IsUnit (evalMat idx fun i t => σ i (b t)) := by
  obtain ⟨ω, hω⟩ := OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost.small_basis L
  let e : Fin (Module.finrank ℚ L) ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, Fintype.card_fin])
  let A := (Algebra.embeddingsMatrixReindex ℚ ℂ ω e)ᵀ
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      ← pow_ne_zero_iff two_ne_zero, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      map_ne_zero]
    exact Algebra.discr_not_zero_of_basis ℚ ω
  obtain ⟨idx, x, hx, heval⟩ := specialize_evalMat (ι := ι) (m := m) (by simpa using h) A hA
  let ω' : Fin (Module.finrank ℚ L) → 𝓞 L := fun j => ⟨ω j, (hω j).1⟩
  let b (t : ι) := ∑ j, ω' j * x (t, j)
  have hb t : algebraMap (𝓞 L) L (b t) = ∑ j, ω j * x (t, j) := by
    simp only [b, map_sum, map_mul, map_natCast]
    rfl
  refine ⟨b, ?_, fun i => (e i).toRingHom.comp (algebraMap (𝓞 L) L), idx, ?_⟩
  · intro t v
    change v (algebraMap _ _ _) ≤ _
    rw [hb]
    refine (v.val.sum_le ..).trans ?_
    have step j : v (ω j * x (t, j)) ≤ 64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)) := by
      rw [map_mul, InfinitePlace.map_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _) |>.trans
        (mul_le_mul_of_nonneg_right ((hω j).2 v) (by positivity))
      exact_mod_cast show x (t, j) ≤ (Module.finrank ℚ L) * m by simpa using hx (t, j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  · simp only [RingHom.comp_apply, hb, map_sum, map_mul, map_natCast]
    exact heval

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.TaylorCoefficients
section

/-!
# Independent Taylor coefficients

Over a field, interpolation on values implies interpolation of jets after a controlled
increase in degree. Extract monomials whose jets form a basis. Consequently, at the point
provided by `generators`, jets on suitable monomials are linearly independent over ℤ.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}

/-! ## Quotient by the jet ideal -/

/-- Quotient map to jets (around zero). -/
abbrev trunc (s : ℕ) :=
  Ideal.Quotient.mk (idealOfVars ι R ^ s)

lemma trunc_eq_iff (hs : 0 < s) (p q : MvPolynomial ι R) :
    trunc s p = trunc s q ↔ coeffVec (s - 1) p = coeffVec (s - 1) q := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  simp only [coeff_sub, sub_eq_zero]
  constructor
  · exact fun h => funext fun α => h _ (lt_of_le_of_lt α.le (by omega))
  · exact fun h α hα => congrFun h ⟨α, by omega⟩

lemma trunc_pow {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (s : ℕ) :
    trunc s (p ^ s) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ _
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro α h
  have : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
  subst α
  exact hp

/-! ## Sparse polynomials -/

section

variable [Fintype κ] (idx : κ → Mon ι m)

/-- Make a polynomial supported on chosen monomials. -/
def sparse (x : κ → R) : MvPolynomial ι R :=
  ∑ j, monomial (idx j).val (x j)

/- Generalizing calculations on `fromCoeffs` in Transcendence.Shared.PolyAction.Coords. -/

lemma deg_sparse (x : κ → R) : (sparse idx x).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (idx j).le

lemma map_sparse (f : R →+* S) (x : κ → R) :
    map f (sparse idx x) = sparse idx (f ∘ x) := by simp [sparse]

lemma eval_sparse (x : κ → R) (z : κ → ι → R) (i : κ) :
    eval (z i) (sparse idx x) = (evalMat idx z *ᵥ x) i := by
  rw [sparse, map_sum]
  exact Finset.sum_congr rfl fun j _ => eval_monomial.trans (mul_comm ..)

end

/-! ## Interpolation -/

variable {idx : κ → Mon ι m}

section

variable [Fintype κ] [DecidableEq κ] {z : κ → ι → R}

/-- Polynomial indicating a single point to order `s`. -/
lemma exists_indicator (hz : IsUnit (evalMat idx z)) (s : ℕ) (j : κ) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) ∧
      ∀ i, trunc s (translate (z i) p) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz
    (fun i => if i = j then 1 else 0)
  let e := sparse idx x
  refine ⟨1 - (1 - e ^ s) ^ s, ?_, ?_⟩
  · have bound (q : MvPolynomial ι R) (n) (h : q.totalDegree ≤ n) :
        (1 - q ^ s).totalDegree ≤ s * n :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ h)))
    exact bound _ _ (bound _ _ (deg_sparse ..))
  · intro i
    have he : constantCoeff (translate (z i) e) = if i = j then 1 else 0 := by
      rw [constantCoeff_translate, eval_sparse, hx]
    simp only [map_sub (translate (z i)), map_one (translate (z i)), map_pow (translate (z i))]
    rw [map_sub, map_one]
    split_ifs at he ⊢
    · rw [trunc_pow, sub_zero]
      rw [map_sub, map_one, map_pow, he, one_pow, sub_self]
    · rw [map_pow, map_sub, map_one, trunc_pow he, sub_zero, one_pow, sub_self]

/-- Interpolate arbitrary jets. -/
lemma interpolate [Finite ι] (hz : IsUnit (evalMat idx z)) (hs : 0 < s)
    (y : κ → Mon ι (s - 1) → R) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) + s ∧
      ∀ i, coeffVec (s - 1) (translate (z i) p) = y i := by
  choose e de he using exists_indicator hz s
  refine ⟨∑ j, e j * translate (-z j) (fromCoeffs (y j)), ?_, fun i => ?_⟩
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans
      (add_le_add (de j) ((totalDegree_translate_le ..).trans ?_))
    exact (totalDegree_fromCoeffs _).trans (Nat.sub_le ..)
  · refine Eq.trans ?_ (coeffVec_fromCoeffs _)
    rw [← trunc_eq_iff hs]
    simp [he, translate_translate]

end

/-- Columns: chosen monomials. Rows: Taylor coefficients at chosen points. -/
def jetMat (s : ℕ) (q : ν → Mon ι m) (z : κ → ι → R) :
    Matrix (κ × Mon ι (s - 1)) ν R :=
  Matrix.of fun i j => coeffVec _ (translate (z i.1) (monomial (q j).val 1)) i.2

lemma jetMat_sparse [Fintype ν] (s : ℕ) (q : ν → Mon ι m) (x : ν → R)
    (z : κ → ι → R) (i : κ) (α : Mon ι (s - 1)) :
    coeffVec _ (translate (z i) (sparse q x)) α = (jetMat s q z *ᵥ x) (i, α) := by
  rw [sparse, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial (q j).val (x j) = x j • monomial (q j).val (1 : R)
      by simp [smul_monomial],
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..

variable {K : Type*} [Field K]

lemma jetMat_minor [Fintype κ] [DecidableEq κ] [Finite ι] [DecidableEq ι]
    {z : κ → ι → K} (hz : IsUnit (evalMat idx z)) (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s), IsUnit (jetMat s q z) := by
  let M := s * (s * m) + s
  let A := jetMat (m := M) s id z
  have surj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨p, dp, hp⟩ := interpolate hz hs (fun i α => y (i, α))
    refine ⟨coeffVec M p, ?_⟩
    funext ⟨i, α⟩
    have he : sparse id (coeffVec M p) = p := fromCoeffs_coeffVec dp
    unfold A
    rw [← jetMat_sparse, he, hp]
  have hrank : A.rank = Fintype.card (κ × Mon ι (s - 1)) := by
    change Function.Surjective A.mulVecLin at surj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
    simp
  obtain ⟨q, hq⟩ := A.exists_independent_cols hrank.ge
  exact ⟨q, Matrix.linearIndependent_cols_iff_isUnit.mp hq⟩

/-! ## Jet at an integral point -/

/-- Taylor expansion of an integer polynomial around `b`. -/
def expandAt (b : ι → R) : MvPolynomial ι ℤ →+* MvPolynomial ι R :=
  (translate b).toRingHom.comp (map (Int.castRingHom R))

lemma expandAt_apply (b : ι → R) (p : MvPolynomial ι ℤ) :
    expandAt b p = translate b (map (Int.castRingHom R) p) := rfl

lemma map_expandAt (f : R →+* S) (b : ι → R) (p : MvPolynomial ι ℤ) :
    map f (expandAt b p) = expandAt (f ∘ b) p := by
  rw [expandAt_apply, expandAt_apply, map_translate, map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom S)]

/-- First Taylor coefficients. -/
def jetAt (s : ℕ) (b : ι → R) :
    MvPolynomial ι ℤ →+ (Mon ι (s - 1) → R) :=
  (coeffVec _).toAddMonoidHom.comp (expandAt b).toAddMonoidHom

lemma jetAt_apply (s : ℕ) (b : ι → R) (p : MvPolynomial ι ℤ) :
    jetAt s b p = coeffVec (s - 1) (expandAt b p) := rfl

variable [CharZero K] [Fintype κ] [DecidableEq κ] {b : ι → R} {σ : κ → R →+* K}

lemma inj_via_matrix (A : Matrix κ κ K) (hA : IsUnit A) (x y : κ → ℤ)
    (h : A *ᵥ (Int.castRingHom K ∘ x) = A *ᵥ (Int.castRingHom K ∘ y)) :
    x = y := by
  funext i
  exact Int.cast_injective (α := K) (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA h) i)

/-- Evaluations at `b` are independent. -/
lemma injective_value_sparse (hz : IsUnit (evalMat idx fun i => σ i ∘ b)) :
    Function.Injective (fun x => constantCoeff (expandAt b (sparse idx x))) := by
  intro x y h
  apply inj_via_matrix _ hz
  funext i
  rw [← eval_sparse, ← eval_sparse]
  have hh := congrArg (σ i) h
  simp only [← constantCoeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, constantCoeff_translate, map_sparse] using hh

/-- Sufficiently many independent jet evaluations. -/
lemma injective_jet_sparse [Finite ι] (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s),
      Function.Injective (fun x => jetAt s b (sparse q x)) := by
  classical
  obtain ⟨q, hq⟩ := jetMat_minor hz hs
  refine ⟨q, fun x y h => inj_via_matrix _ hq x y ?_⟩
  funext ⟨i, α⟩
  rw [← jetMat_sparse, ← jetMat_sparse]
  have hh := congrArg (σ i) (congrFun h α)
  simp only [jetAt_apply, coeffVec_apply, ← coeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, map_sparse, coeffVec_apply] using hh

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

end
end
