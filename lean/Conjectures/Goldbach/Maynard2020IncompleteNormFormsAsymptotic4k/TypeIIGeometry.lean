import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EisensteinField

namespace MaynardTypeIIGeometry

open Polynomial

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]

structure ShortRatio (α : K) (k : ℕ) (x : K) where
  num : F[X]
  den : F[X]
  num_mem : num ∈ degreeLT F k
  den_mem : den ∈ degreeLT F k
  den_ne : den ≠ 0
  equation : x * aeval α den = aeval α num

private theorem short_zero {α : K} {k : ℕ} (hα : k ≤ (minpoly F α).natDegree)
    {p : F[X]} (hp : p ∈ degreeLT F k) (he : aeval α p = 0) : p = 0 := by
  by_contra h
  have hd := natDegree_le_of_dvd (minpoly.dvd F α he) h
  have hl := (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp hp)
  omega

private theorem short_mul {m n : ℕ} {p q : F[X]} (hp : p ∈ degreeLT F m) (hq : q ∈ degreeLT F n) :
    p*q ∈ degreeLT F (m+n) := by
  by_cases h : p*q=0
  · rw [h]
    exact Submodule.zero_mem _
  obtain ⟨hp',hq'⟩ := mul_ne_zero_iff.mp h
  apply mem_degreeLT.mpr
  apply (natDegree_lt_iff_degree_lt h).mp
  rw [natDegree_mul hp' hq']
  have := (natDegree_lt_iff_degree_lt hp').2 (mem_degreeLT.mp hp)
  have := (natDegree_lt_iff_degree_lt hq').2 (mem_degreeLT.mp hq)
  omega

noncomputable def evalMultiple (α x : K) (k : ℕ) : degreeLT F k →ₗ[F] K :=
  (LinearMap.mulLeft F x).comp ((aeval α).toLinearMap.comp (degreeLT F k).subtype)

noncomputable def pairMap (α x b : K) (k : ℕ) : (degreeLT F k × degreeLT F k) →ₗ[F] K :=
  (evalMultiple α x k).coprod (-(evalMultiple α b k))

private theorem pair_apply (α x b : K) (k : ℕ) (q p : degreeLT F k) :
    pairMap (F := F) α x b k (q,p) = x * aeval α (q : F[X]) - b * aeval α (p : F[X]) := by
  simp only [pairMap, evalMultiple, LinearMap.coprod_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, LinearMap.mulLeft_apply]
  rw [sub_eq_add_neg]
  rfl

theorem pair_degenerate_iff {α x b : K} {k : ℕ} (hb : b ≠ 0)
    (hk : k ≤ (minpoly F α).natDegree) :
    ¬Function.Injective (pairMap (F := F) α x b k) ↔
      Nonempty (ShortRatio (F := F) α k (x/b)) := by
  constructor
  · intro h
    obtain ⟨⟨q,p⟩, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hz => h (LinearMap.ker_eq_bot.mp hz))
    have he := sub_eq_zero.mp ((pair_apply α x b k q p).symm.trans (LinearMap.mem_ker.mp hker))
    have hq : (q : F[X]) ≠ 0 := by
      intro hz
      have hp : (p : F[X]) = 0 := short_zero hk p.property (by
        rw [hz, map_zero, mul_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hb)
      exact hne (Prod.ext (Subtype.ext hz) (Subtype.ext hp))
    exact ⟨⟨p,q,p.property,q.property,hq,by
      rw [div_mul_eq_mul_div, div_eq_iff hb, he, mul_comm]⟩⟩
  · rintro ⟨r⟩ h
    let q : degreeLT F k := ⟨r.den,r.den_mem⟩
    let p : degreeLT F k := ⟨r.num,r.num_mem⟩
    have hc := r.equation
    rw [div_mul_eq_mul_div, div_eq_iff hb] at hc
    have hzero : pairMap (F := F) α x b k (q,p) = 0 := by
      rw [pair_apply]
      change x * aeval α r.den - b * aeval α r.num = 0
      rw [hc, mul_comm b, sub_self]
    have hz := h (hzero.trans (map_zero _).symm)
    exact r.den_ne (congrArg (fun z : degreeLT F k × degreeLT F k => (z.1 : F[X])) hz)

noncomputable def ShortRatio.specialize {α : K} {k : ℕ} {x : K}
    (r : ShortRatio (F := F) α k x) (β : E) : E := aeval β r.num / aeval β r.den

private theorem den_value_ne {α : K} {k : ℕ} {x : K} (r : ShortRatio (F := F) α k x)
    {β : E} (hβ : k ≤ (minpoly F β).natDegree) : aeval β r.den ≠ 0 :=
  fun hz => r.den_ne (short_zero hβ r.den_mem hz)

private theorem specialize_add {α : K} {β : E} {k : ℕ}
    (hα : 3*k ≤ (minpoly F α).natDegree) (hβ : k ≤ (minpoly F β).natDegree)
    {x y z : K} (r : ShortRatio (F := F) α k x) (s : ShortRatio (F := F) α k y)
    (t : ShortRatio (F := F) α k z) (he : z=x+y) :
    t.specialize β = r.specialize β + s.specialize β := by
  subst z
  let H : F[X] := t.num*r.den*s.den - (r.num*s.den+s.num*r.den)*t.den
  have hH : H ∈ degreeLT F (k+k+k) := (degreeLT F _).sub_mem
    (short_mul (short_mul t.num_mem r.den_mem) s.den_mem)
    (short_mul ((degreeLT F _).add_mem (short_mul r.num_mem s.den_mem) (short_mul s.num_mem r.den_mem)) t.den_mem)
  have hzero : H = 0 := short_zero (by omega : k+k+k ≤ (minpoly F α).natDegree) hH (by
    dsimp only [H]
    rw [map_sub, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, ← t.equation,
      ← r.equation, ← s.equation]
    ring)
  have hspec := congrArg (aeval β) hzero
  simp only [H, map_sub, map_mul, map_add, map_zero] at hspec
  unfold ShortRatio.specialize
  field_simp [den_value_ne r hβ, den_value_ne s hβ, den_value_ne t hβ]
  linear_combination hspec

private theorem specialize_smul {α : K} {β : E} {k : ℕ}
    (hα : 3*k ≤ (minpoly F α).natDegree) (hβ : k ≤ (minpoly F β).natDegree)
    {x z : K} (r : ShortRatio (F := F) α k x) (t : ShortRatio (F := F) α k z)
    (c : F) (he : z=c • x) : t.specialize β = c • r.specialize β := by
  let H : F[X] := t.num*r.den - (c • r.num)*t.den
  have hH : H ∈ degreeLT F (k+k) := (degreeLT F _).sub_mem
    (short_mul t.num_mem r.den_mem) (short_mul ((degreeLT F k).smul_mem c r.num_mem) t.den_mem)
  have hzero : H = 0 := short_zero (by omega : k+k ≤ (minpoly F α).natDegree) hH (by
    dsimp only [H]
    simp only [map_sub, map_mul, ← t.equation, ← r.equation, he, Algebra.smul_def, AlgHom.commutes]
    ring)
  have hspec := congrArg (aeval β) hzero
  simp only [H, map_sub, map_mul, map_zero, Algebra.smul_def, AlgHom.commutes] at hspec
  unfold ShortRatio.specialize
  rw [Algebra.smul_def]
  field_simp [den_value_ne r hβ, den_value_ne t hβ]
  linear_combination hspec

private theorem specialize_ne {α : K} {β : E} {k : ℕ}
    (hα : k ≤ (minpoly F α).natDegree) (hβ : k ≤ (minpoly F β).natDegree)
    {x : K} (r : ShortRatio (F := F) α k x) (hz : r.specialize β = 0) : x = 0 := by
  have hp : r.num = 0 := short_zero hβ r.num_mem
    ((div_eq_zero_iff.mp hz).resolve_right (den_value_ne r hβ))
  have he := r.equation
  rw [hp, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (den_value_ne r hα)

theorem finrank_of_degenerate_pairs [FiniteDimensional F E]
    {α : K} {β : E} {k : ℕ} (hα : 3*k ≤ (minpoly F α).natDegree)
    (hβ : k ≤ (minpoly F β).natDegree) {b : K} (hb : b≠0)
    (L : Submodule F K) (hL : ∀ x ∈ L, ¬Function.Injective (pairMap (F := F) α x b k)) :
    Module.finrank F L ≤ Module.finrank F E := by
  classical
  have hk : k ≤ (minpoly F α).natDegree := by omega
  let r (x : L) : ShortRatio (F := F) α k ((x : K)/b) :=
    Classical.choice ((pair_degenerate_iff hb hk).mp (hL x x.property))
  let φ : L →ₗ[F] E :=
    { toFun := fun x => (r x).specialize β
      map_add' := fun x y => specialize_add hα hβ (r x) (r y) (r (x+y)) (by simp [add_div])
      map_smul' := fun c x => specialize_smul hα hβ (r x) (r (c • x)) c (by simp [Algebra.smul_def, mul_div_assoc]) }
  apply LinearMap.finrank_le_finrank_of_injective (f := φ)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  have hzero := specialize_ne hk hβ (r x) hx
  exact (div_eq_zero_iff.mp hzero).resolve_right hb

open MaynardPureNorm

private noncomputable abbrev quotientAlgebra (n θ : ℕ) : Algebra ℚ (RadicalAlgebra n θ) := inferInstance

theorem rational_linear_subspace_bound {A : Type*} [Field A] [Algebra ℚ A]
    {α b : A} {k : ℕ} (hk : 0 < k) (hα : 3*k ≤ (minpoly ℚ α).natDegree) (hb : b ≠ 0)
    (L : Submodule ℚ A) (hL : ∀ x ∈ L, ¬Function.Injective (pairMap (F := ℚ) α x b k)) :
    Module.finrank ℚ L ≤ k := by
  have htwo : ∃ p : ℕ, p.Prime ∧ p ∣ 2 ∧ ¬p ^ 2 ∣ 2 := ⟨2, Nat.prime_two, dvd_refl _, by decide⟩
  let := radicalField (n := k) (θ := 2) hk htwo
  let := quotientAlgebra k 2
  let := radical_module_finite hk 2
  let β : RadicalAlgebra k 2 := AdjoinRoot.root ((X : ℚ[X])^k-C (2:ℚ))
  have hβ : k ≤ (minpoly ℚ β).natDegree := by
    change k ≤ (minpoly ℚ (AdjoinRoot.root ((X : ℚ[X])^k-C ((2:ℕ):ℚ)))).natDegree
    rw [radical_minpoly hk 2, natDegree_X_pow_sub_C]
  exact (finrank_of_degenerate_pairs (β := β) hα hβ hb L hL).trans_eq (radical_finrank hk 2)

theorem pure_subspace_nondegenerate_pair {n k θ : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField (by omega : 0 < n) hθ
    letI := quotientAlgebra n θ
    ∀ (b : RadicalAlgebra n θ), b ≠ 0 → ∀ L : Submodule ℚ (RadicalAlgebra n θ),
      k < Module.finrank ℚ L → ∃ x ∈ L, Function.Injective
        (pairMap (F := ℚ) (AdjoinRoot.root ((X : ℚ[X])^n-C (θ:ℚ))) x b k) := by
  let := radicalField (by omega : 0 < n) hθ
  let := quotientAlgebra n θ
  intro b hb L hdim
  by_contra! h
  have hα : 3*k ≤ (minpoly ℚ (AdjoinRoot.root ((X : ℚ[X])^n-C (θ:ℚ)))).natDegree := by
    rw [radical_minpoly (by omega) θ, natDegree_X_pow_sub_C]
    exact hn
  exact hdim.not_ge (rational_linear_subspace_bound hk hα hb L h)

def powerRows (α x b : K) (k : ℕ) : Fin k ⊕ Fin k → K :=
  Sum.elim (fun i => x * α ^ i.val) (fun i => b * α ^ i.val)

private theorem basis_image_independent_iff {ι V W : Type*} [Fintype ι]
    [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    (B : Module.Basis ι F V) (T : V →ₗ[F] W) :
    LinearIndependent F (T ∘ B) ↔ Function.Injective T := by
  classical
  constructor
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hsum := congrArg (fun z => T z) (B.sum_repr v)
    simp only [map_sum, map_smul, hv] at hsum
    have hcoeff := (Fintype.linearIndependent_iff.mp h) (B.repr v) hsum
    apply B.repr.injective
    ext i
    simpa using hcoeff i
  · intro h
    exact B.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr h)

theorem powerRows_independent_iff (α x b : K) (k : ℕ) :
    LinearIndependent F (powerRows α x b k) ↔ Function.Injective (pairMap (F := F) α x b k) := by
  let b₀ := degreeLT.basis F k
  let B := b₀.prod (b₀.map (LinearEquiv.neg F))
  have hc : pairMap (F := F) α x b k ∘ B = powerRows α x b k := by
    funext i
    change pairMap α x b k ((B i).1, (B i).2) = _
    rw [pair_apply]
    cases i <;> simp [powerRows, B, b₀, Module.Basis.prod_apply]
  rw [← hc]
  exact basis_image_independent_iff B _

private noncomputable def reverseCoords {n : ℕ} {R V : Type*} [Field R] [AddCommGroup V]
    [Module R V] (B : Module.Basis (Fin n) R V) : V →ₗ[R] (Fin n → R) where
  toFun x j := B.repr x j.rev
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

private theorem reverseCoords_injective {n : ℕ} {R V : Type*} [Field R] [AddCommGroup V]
    [Module R V] (B : Module.Basis (Fin n) R V) : Function.Injective (reverseCoords B) := by
  intro x y h
  apply B.repr.injective
  ext i
  simpa [reverseCoords] using congrFun h i.rev

theorem reversed_row_apply {R : Type*} [Field R] {n : ℕ} (hn : 0 < n) (θ : R)
    (x : AdjoinRoot (purePolynomial n θ)) (i j : Fin n) :
    (Algebra.leftMulMatrix (basis hn θ) x) i.rev j =
      (basis hn θ).repr (x * (AdjoinRoot.root (purePolynomial n θ)) ^ i.val) j.rev := by
  let B := basis hn θ
  let c : ℕ → R := fun t => if h:t<n then B.repr x ⟨t,h⟩ else 0
  have hrepr : element n θ c = x := by
    rw [← B.sum_repr x]
    unfold element
    apply Finset.sum_congr rfl
    intro u _
    simp [c, B, basis_apply]
  have hsym : (Algebra.leftMulMatrix B x) i.rev j = (Algebra.leftMulMatrix B x) j.rev i := by
    rw [← hrepr, show B = basis hn θ from rfl, leftMulMatrix_eq]
    simp only [Matrix.of_apply, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs
    · exact congrArg c (by omega)
    · omega
    · omega
    · exact congrArg (fun t => θ * c t) (by omega)
  refine hsym.trans ?_
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change B.repr (x * (basis hn θ i)) j.rev = _
  rw [basis_apply]

noncomputable def tailRows {R : Type*} [Field R] {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (θ : R)
    (x b : AdjoinRoot (purePolynomial n θ)) : Matrix (Fin k ⊕ Fin k) (Fin n) R :=
  Matrix.of fun ij j => Sum.elim
    (fun i : Fin k => (Algebra.leftMulMatrix (basis hn θ) x) (i.castLE hkn).rev j)
    (fun i : Fin k => (Algebra.leftMulMatrix (basis hn θ) b) (i.castLE hkn).rev j) ij

theorem independent_tailRows_iff {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField hn hθ
    letI := quotientAlgebra n θ
    ∀ x b : RadicalAlgebra n θ,
      LinearIndependent ℚ (tailRows hn hkn (θ:ℚ) x b).row ↔ Function.Injective
        (pairMap (F := ℚ) (AdjoinRoot.root ((X : ℚ[X])^n-C (θ:ℚ))) x b k) := by
  let := radicalField hn hθ
  let := quotientAlgebra n θ
  intro x b
  let α : RadicalAlgebra n θ := AdjoinRoot.root (purePolynomial n (θ:ℚ))
  let V : RadicalAlgebra n θ →ₗ[ℚ] (Fin n → ℚ) := reverseCoords (basis hn (θ:ℚ))
  have heq : (tailRows hn hkn (θ:ℚ) x b).row = V ∘ powerRows α x b k := by
    funext i j
    cases i with
    | inl i => exact reversed_row_apply hn (θ:ℚ) x (i.castLE hkn) j
    | inr i => exact reversed_row_apply hn (θ:ℚ) b (i.castLE hkn) j
  rw [heq]
  exact (LinearMap.linearIndependent_iff V (LinearMap.ker_eq_bot.mpr (reverseCoords_injective _))).trans
    (powerRows_independent_iff α x b k)

theorem independent_rows_iff_minor {R I J : Type*} [Field R] [Fintype I] [DecidableEq I]
    [Fintype J] (A : Matrix I J R) :
    LinearIndependent R A.row ↔ ∃ j : I ↪ J, (A.submatrix id j).det ≠ 0 := by
  classical
  constructor
  · intro hi
    obtain ⟨B, col, hinj, hspan, hc⟩ := exists_linearIndependent' R A.col
    let := Finite.of_injective col hinj
    let := Fintype.ofFinite B
    have hcard : Fintype.card B = Fintype.card I := calc
      _ = Set.finrank R (Set.range (A.col ∘ col)) := linearIndependent_iff_card_eq_finrank_span.mp hc
      _ = A.rank := by rw [Set.finrank, hspan, A.rank_eq_finrank_span_cols]
      _ = _ := hi.rank_matrix
    let e : I ≃ B := Fintype.equivOfCardEq hcard.symm
    let j : I ↪ J := ⟨col ∘ e, hinj.comp e.injective⟩
    have hcols : LinearIndependent R (A.submatrix id j).col :=
      (linearIndependent_equiv e).2 hc
    exact ⟨j, ((A.submatrix id j).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero⟩
  · rintro ⟨j,h⟩
    have hr : LinearIndependent R (A.submatrix id j).row := Matrix.linearIndependent_row_iff_isUnit.mpr
      ((A.submatrix id j).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
    let restrict : (J → R) →ₗ[R] (I → R) :=
      { toFun := fun x i => x (j i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply LinearIndependent.of_comp restrict
    exact hr

theorem pure_subspace_nonzero_minor {n k θ : ℕ} (hk : 0 < k) (hkn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) :
    letI := radicalField (by omega : 0 < n) hθ
    letI := quotientAlgebra n θ
    ∀ (b : RadicalAlgebra n θ), b ≠ 0 → ∀ L : Submodule ℚ (RadicalAlgebra n θ),
      k < Module.finrank ℚ L → ∃ x ∈ L, ∃ j : Fin k ⊕ Fin k ↪ Fin n,
        ((tailRows (by omega : 0<n) (by omega : k≤n) (θ:ℚ) x b).submatrix id j).det ≠ 0 := by
  let := radicalField (by omega : 0 < n) hθ
  let := quotientAlgebra n θ
  intro b hb L hL
  obtain ⟨x,hx,hpair⟩ := pure_subspace_nondegenerate_pair hk hkn hθ b hb L hL
  exact ⟨x,hx, (independent_rows_iff_minor _).1 ((independent_tailRows_iff (by omega) (by omega) hθ x b).2 hpair)⟩

theorem double_kernel_finrank {R : Type*} [Field R] {n k : ℕ}
    (A : Matrix (Fin k ⊕ Fin k) (Fin n) R)
    (hA : ∃ j : Fin k ⊕ Fin k ↪ Fin n, (A.submatrix id j).det ≠ 0) :
    Module.finrank R A.mulVecLin.ker = n - 2*k := by
  have hr := ((independent_rows_iff_minor A).mpr hA).rank_matrix
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank R A.mulVecLin.ker = _ at h
  rw [hr, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

end MaynardTypeIIGeometry
