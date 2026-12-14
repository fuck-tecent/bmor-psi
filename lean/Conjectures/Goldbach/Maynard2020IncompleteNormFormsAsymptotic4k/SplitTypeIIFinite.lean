import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIGeometry
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorLatticeIndex

namespace MaynardTypeIISelectedRank

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

noncomputable def constraints (α : Fin n → K) (E : (Fin m → K) →ₗ[K] (Fin n → K))
    (A B : K[X]) : ((Fin m → K) × (Fin m → K)) →ₗ[K] (Fin n → K) where
  toFun v h := A.eval (α h) * E v.1 h + B.eval (α h) * E v.2 h
  map_add' v w := by ext h; simp; ring
  map_smul' c v := by ext h; simp [smul_eq_mul]; ring

noncomputable def commonSelected (α : Fin n → K) (j : Fin m ↪ Fin n) (A B : K[X]) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => A.eval (α (j i)) = 0 ∧ B.eval (α (j i)) = 0

theorem card_commonSelected_le (α : Fin n → K) (hα : Function.Injective α) (j : Fin m ↪ Fin n)
    (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0) :
    (commonSelected α j A B).card ≤ (GCDMonoid.gcd A B).natDegree := by
  classical
  let G := GCDMonoid.gcd A B
  have hg : G ≠ 0 := by
    intro he
    have hz := (gcd_eq_zero_iff A B).mp he
    exact hAB.elim (fun h => h hz.1) (fun h => h hz.2)
  have hle : (commonSelected α j A B).card ≤ G.roots.toFinset.card := by
    apply card_le_card_of_injOn (fun i => α (j i))
    · intro i hi
      obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (Polynomial.dvd_iff_isRoot.mp
        (GCDMonoid.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr ha) (Polynomial.dvd_iff_isRoot.mpr hb))))
    · exact (hα.comp j.injective).injOn
  exact hle.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' G))

theorem kernel_finrank_le_common (α : Fin n → K) (j : Fin m ↪ Fin n)
    (E : (Fin m → K) →ₗ[K] (Fin n → K))
    (hE : Function.Surjective (fun x : Fin m → K => fun i => E x (j i))) (A B : K[X]) :
    Module.finrank K (constraints α E A B).ker ≤ m + (commonSelected α j A B).card := by
  classical
  let bad := commonSelected α j A B
  let good := univ.filter fun i : Fin m => i ∉ bad
  let F := constraints α E A B
  let G : (Fin n → K) →ₗ[K] (↥good → K) :=
    { toFun := fun v i => v (j i.val), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let H := G.comp F
  have hsur : Function.Surjective H := by
    intro y
    let a := fun i : Fin m => if h : i ∈ good then
        if A.eval (α (j i)) = 0 then 0 else y ⟨i,h⟩ / A.eval (α (j i)) else 0
    let b := fun i : Fin m => if h : i ∈ good then
        if A.eval (α (j i)) = 0 then y ⟨i,h⟩ / B.eval (α (j i)) else 0 else 0
    obtain ⟨u,hu⟩ := hE a
    obtain ⟨v,hv⟩ := hE b
    refine ⟨(u,v), ?_⟩
    funext i
    change A.eval (α (j i.val)) * E u (j i.val) + B.eval (α (j i.val)) * E v (j i.val) = y i
    have hu₀ : E u (j i.val) = a i.val := congrFun hu i.val
    have hv₀ : E v (j i.val) = b i.val := congrFun hv i.val
    rw [hu₀, hv₀]
    simp only [a, b, dite_eq_left i.property]
    by_cases ha : A.eval (α (j i.val)) = 0
    · have hb : B.eval (α (j i.val)) ≠ 0 := by
        intro he
        exact (mem_filter.mp i.property).2 (mem_filter.mpr ⟨mem_univ _, ha, he⟩)
      simp [ha]
      field_simp
    · simp [ha]
      field_simp
  have hle : F.ker ≤ H.ker := by
    intro v hv
    change G (F v) = 0
    rw [LinearMap.mem_ker.mp hv, map_zero]
  have hnull := H.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur] at hnull
  simp only [finrank_top, Module.finrank_pi, Fintype.card_coe, Module.finrank_prod,
    Fintype.card_fin] at hnull
  have hsum : good.card + bad.card = m := by
    have hgc : good = badᶜ := by ext; simp [good]
    have hn := Finset.card_le_univ bad
    rw [hgc, Finset.card_compl, Fintype.card_fin]
    simpa only [Fintype.card_fin] using Nat.sub_add_cancel hn
  have hm := Submodule.finrank_mono hle
  change Module.finrank K F.ker ≤ m + bad.card
  omega

theorem kernel_finrank_le (α : Fin n → K) (hα : Function.Injective α) (j : Fin m ↪ Fin n)
    (E : (Fin m → K) →ₗ[K] (Fin n → K))
    (hE : Function.Surjective (fun x : Fin m → K => fun i => E x (j i)))
    (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Module.finrank K (constraints α E A B).ker ≤ m + (GCDMonoid.gcd A B).natDegree :=
  (kernel_finrank_le_common α j E hE A B).trans
    (Nat.add_le_add_left (card_commonSelected_le α hα j A B hAB) m)

theorem kernel_card_le [Fintype K] (α : Fin n → K) (hα : Function.Injective α) (j : Fin m ↪ Fin n)
    (E : (Fin m → K) →ₗ[K] (Fin n → K))
    (hE : Function.Surjective (fun x : Fin m → K => fun i => E x (j i)))
    (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0) :
    Nat.card (constraints α E A B).ker ≤ Fintype.card K ^ (m + (GCDMonoid.gcd A B).natDegree) := by
  classical
  let V := (constraints α E A B).ker
  let := Fintype.ofFinite V
  calc
    Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    _ = (Fintype.card K) ^ Module.finrank K V := Module.card_eq_pow_finrank
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (kernel_finrank_le α hα j E hE A B hAB)

end MaynardTypeIISelectedRank

namespace MaynardSplitRows

open Finset Polynomial MaynardPureNorm

variable {R : Type*} [CommRing R]

noncomputable def evaluation {n : ℕ} (α : Fin n → R) (x : ℕ → R) (j : Fin n) : R :=
  ∑ i : Fin n, x i.val * α j ^ i.val

noncomputable def reversedVandermonde {n : ℕ} (α : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.vandermonde α).transpose.submatrix Fin.revPerm id

theorem reversedVandermonde_apply {n : ℕ} (α : Fin n → R) (s j : Fin n) :
    reversedVandermonde α s j = α j ^ s.rev.val := rfl

theorem reversedVandermonde_unit {n : ℕ} (α : Fin n → R) (h : IsUnit (Matrix.vandermonde α).det) :
    IsUnit (reversedVandermonde α) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [reversedVandermonde, Matrix.det_permute, Matrix.det_transpose]
  exact ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))).isUnit.map (Int.castRingHom R)).mul h

noncomputable def rawMatrix (n : ℕ) (θ : R) (x : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r s => if s.val ≤ r.val then x (r.val - s.val) else θ * x (n + r.val - s.val)

noncomputable def rawTail {n k : ℕ} (hkn : k ≤ n) (θ : R) (x y : ℕ → R) :
    Matrix (Fin k ⊕ Fin k) (Fin n) R :=
  Matrix.of fun v s => v.elim (fun i => rawMatrix n θ x (i.castLE hkn).rev s)
    (fun i => rawMatrix n θ y (i.castLE hkn).rev s)

noncomputable def splitRows {n : ℕ} (k : ℕ) (α x y : Fin n → R) : Matrix (Fin k ⊕ Fin k) (Fin n) R :=
  Matrix.of fun v j => v.elim (fun i => x j * α j ^ i.val) (fun i => y j * α j ^ i.val)

theorem rawTail_eq_actual {K : Type*} [Field K] {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (θ : K) (x y : ℕ → K) : rawTail hkn θ x y =
      MaynardTypeIIGeometry.tailRows hn hkn θ (element n θ x) (element n θ y) := by
  ext i s
  cases i <;> simp [rawTail, MaynardTypeIIGeometry.tailRows, leftMulMatrix_eq, rawMatrix]

private theorem antidiagonal {n : ℕ} (θ : R) (x : ℕ → R) (i j : Fin n) :
    rawMatrix n θ x i.rev j = rawMatrix n θ x j.rev i := by
  simp only [rawMatrix, Matrix.of_apply, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs
  · exact congrArg x (by omega)
  · omega
  · omega
  · exact congrArg (fun i => θ*x i) (by omega)

private theorem eval_at_root {n : ℕ} (hn : 0 < n) (θ z : R) (hz : z^n=θ)
    (x : ℕ → R) (i : Fin n) :
    (∑ j : Fin n, rawMatrix n θ x i.rev j * z ^ j.rev.val) =
      (∑ j : Fin n, x j.val * z ^ j.val) * z ^ i.val := by
  nontriviality R
  let f := purePolynomial n θ
  let B := basis hn θ
  let a := AdjoinRoot.root f
  let y := element n θ x
  have hz' : Polynomial.eval₂ (RingHom.id R) z f = 0 := by
    simp [f,purePolynomial,hz]
  let ev := AdjoinRoot.lift (RingHom.id R) z hz'
  have ha : ev a = z := AdjoinRoot.lift_root hz'
  have hsm (c : R) (u : AdjoinRoot f) : ev (c • u) = c * ev u := by
    rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq]
    exact congrArg (fun t => t * ev u) (AdjoinRoot.lift_of hz')
  have hy : ev y = ∑ j : Fin n, x j.val * z ^ j.val := by
    dsimp only [y, element]
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [hsm, map_pow]
    exact congrArg (fun t => x j.val * t^j.val) ha
  have hrepr (w : AdjoinRoot f) : ∑ j : Fin n, B.repr w j * z^j.val = ev w := by
    have he := congrArg ev (B.sum_repr w)
    rw [map_sum] at he
    refine (sum_congr rfl (fun j _ => ?_)).trans he
    rw [hsm]
    change B.repr w j * z^j.val = B.repr w j * ev (basis hn θ j)
    rw [basis_apply, map_pow, ha]
  calc
    _ = ∑ j : Fin n, B.repr (y*a^i.val) j.rev * z ^ j.rev.val := by
      apply sum_congr rfl
      intro j _
      refine congrArg (fun v => v*z^j.rev.val) ?_
      rw [antidiagonal]
      have he : Algebra.leftMulMatrix B y = rawMatrix n θ x := leftMulMatrix_eq hn θ x
      rw [← he, Algebra.leftMulMatrix_eq_repr_mul]
      change B.repr (y * basis hn θ i) j.rev = _
      rw [basis_apply]
    _ = ∑ j : Fin n, B.repr (y*a^i.val) j * z^j.val :=
      Equiv.sum_comp Fin.revPerm (fun j : Fin n => B.repr (y*a^i.val) j * z^j.val)
    _ = ev (y*a^i.val) := hrepr _
    _ = _ := by rw [map_mul, map_pow, ha, hy]

theorem rawTail_mul_reversedVandermonde {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (θ : R)
    (α : Fin n → R) (hroot : ∀ j, α j ^ n = θ) (x y : ℕ → R) :
    rawTail hkn θ x y * reversedVandermonde α = splitRows k α (evaluation α x) (evaluation α y) := by
  ext i j
  rw [Matrix.mul_apply]
  cases i with
  | inl i => exact eval_at_root hn θ (α j) (hroot j) x (i.castLE hkn)
  | inr i => exact eval_at_root hn θ (α j) (hroot j) y (i.castLE hkn)

theorem maxMinorIdeal_raw_eq_split {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (θ : R)
    (α : Fin n → R) (hroot : ∀ j, α j ^ n = θ) (hV : IsUnit (Matrix.vandermonde α).det) (x y : ℕ → R) :
    MaynardTypeIIMinorIdeal.maxMinorIdeal (rawTail hkn θ x y) =
      MaynardTypeIIMinorIdeal.maxMinorIdeal (splitRows k α (evaluation α x) (evaluation α y)) := by
  rw [← rawTail_mul_reversedVandermonde hn hkn θ α hroot x y]
  exact (MaynardTypeIIMinorIdeal.maxMinorIdeal_mul_eq _ _ (reversedVandermonde_unit α hV)).symm

theorem map_vandermonde_unit {K S : Type*} [Field K] [CommRing S] {n : ℕ} (α : Fin n → K)
    (hα : Function.Injective α) (φ : K →+* S) :
    IsUnit (Matrix.vandermonde (φ ∘ α)).det := by
  have h : IsUnit (Matrix.vandermonde α).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  have he : (Matrix.vandermonde (φ ∘ α)).det = φ (Matrix.vandermonde α).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (φ (α i))^j.val = φ ((α i)^j.val)
    exact (map_pow ..).symm
  rw [he]
  exact h.map φ

theorem enumerate_pure_roots {K : Type*} [Field K] {n : ℕ} {θ : K}
    (hn : (n:K) ≠ 0) (hθ : θ ≠ 0) (hs : ((X:K[X])^n-C θ).Splits) :
    ∃ α : Fin n → K, Function.Injective α ∧ ∀ j, α j ^ n = θ := by
  classical
  let f : K[X] := X^n-C θ
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have hf : f ≠ 0 := (monic_X_pow_sub_C θ hn0).ne_zero
  have hs' : f.roots.Nodup := nodup_roots (separable_X_pow_sub_C θ hn hθ)
  have hc : Fintype.card f.roots.toFinset = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hs', splits_iff_card_roots.mp hs]
    exact natDegree_X_pow_sub_C θ
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(fun j => (e j).val), Subtype.val_injective.comp e.injective, ?_⟩
  intro j
  have hmem := (mem_roots hf).mp (Multiset.mem_toFinset.mp (e j).property)
  simpa [f, Polynomial.IsRoot.def, sub_eq_zero] using hmem

noncomputable def evalVector {K : Type*} [Field K] {n : ℕ}
    (α v : Fin n → K) : Fin n → K := (Matrix.vandermonde α).mulVec v

theorem evalVector_apply {K : Type*} [Field K] {n : ℕ} (α v : Fin n → K) (j : Fin n) :
    evalVector α v j = ∑ i : Fin n, v i * α j^i.val := by
  simp only [evalVector, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm]

theorem independent_evaluation_coordinates {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → K)
    (hv : LinearIndependent K v) :
    ∃ j : Fin m ↪ Fin n, Function.Bijective (fun t : Fin m → K => fun a : Fin m =>
      ∑ i : Fin m, t i * evalVector α (v i) (j a)) := by
  classical
  let V := Matrix.vandermonde α
  have hunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα))
  have hV : Function.Injective V.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  let M : Matrix (Fin m) (Fin n) K := Matrix.of (fun i j => evalVector α (v i) j)
  have hM : LinearIndependent K M.row := hv.map' V.mulVecLin (LinearMap.ker_eq_bot.mpr hV)
  obtain ⟨j,hj⟩ := (MaynardTypeIIGeometry.independent_rows_iff_minor M).mp hM
  have hC : IsUnit (M.submatrix id j) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj)
  exact ⟨j, Matrix.vecMul_injective_iff_isUnit.mpr hC, Matrix.vecMul_surjective_iff_isUnit.mpr hC⟩

theorem splitting_field_coordinates {K : Type*} [Field K] {n : ℕ} {θ : K}
    (hn : (n:K) ≠ 0) (hθ : θ ≠ 0) :
    let L := ((X:K[X])^n-C θ).SplittingField
    ∃ α : Fin n → L, Function.Injective α ∧ ∀ j, α j ^ n = algebraMap K L θ := by
  let f : K[X] := X^n-C θ
  let L := f.SplittingField
  change ∃ α : Fin n → L, Function.Injective α ∧ ∀ j, α j ^ n = algebraMap K L θ
  apply enumerate_pure_roots (K := L)
  · have he := (algebraMap K L).injective.ne hn
    simpa only [map_natCast, map_zero] using he
  · simpa only [map_zero] using (algebraMap K L).injective.ne hθ
  · have H := Polynomial.IsSplittingField.splits L f
    simpa only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using H

noncomputable def parameterCoefficients {K S : Type*} [Field K] [CommRing S] {n m : ℕ}
    (φ : K →+* S) (v : Fin m → Fin n → K) (t : Fin m → S) (l : ℕ) : S :=
  if h : l<n then ∑ a, t a * φ (v a ⟨l,h⟩) else 0

theorem evaluation_parameters {K S : Type*} [Field K] [CommRing S] {n m : ℕ}
    (φ : K →+* S) (α : Fin n → K) (v : Fin m → Fin n → K) (t : Fin m → S) (j : Fin n) :
    evaluation (φ ∘ α) (parameterCoefficients φ v t) j = ∑ a, t a * φ (evalVector α (v a) j) := by
  unfold evaluation
  simp only [parameterCoefficients, Fin.is_lt, ↓reduceDIte, Fin.eta, Function.comp_apply,
    Finset.sum_mul, evalVector_apply, map_sum, map_mul, map_pow, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl fun i _ => mul_assoc ..

theorem parameter_minor_ideal {K S : Type*} [Field K] [CommRing S] {n k m : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) (φ : K →+* S) (θ : K) (α : Fin n → K)
    (hα : Function.Injective α) (hroot : ∀ j, α j ^ n = θ)
    (v : Fin m → Fin n → K) (x y : Fin m → S) :
    MaynardTypeIIMinorIdeal.maxMinorIdeal (rawTail hkn (φ θ) (parameterCoefficients φ v x) (parameterCoefficients φ v y)) =
      MaynardTypeIIMinorIdeal.maxMinorIdeal (splitRows k (φ ∘ α)
        (fun j => ∑ a, x a * φ (evalVector α (v a) j)) (fun j => ∑ a, y a * φ (evalVector α (v a) j))) := by
  have hr (j : Fin n) : (φ ∘ α) j ^ n = φ θ := (map_pow φ (α j) n).symm.trans (congrArg φ (hroot j))
  rw [maxMinorIdeal_raw_eq_split hn hkn (φ θ) (φ ∘ α) hr (map_vandermonde_unit α hα φ)]
  congr 2 <;> funext j <;> exact evaluation_parameters ..

noncomputable def parameterEvaluation {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (v : Fin m → Fin n → K) : (Fin m → K) →ₗ[K] (Fin n → K) :=
  (Matrix.vandermonde α).mulVecLin.comp (Fintype.linearCombination K v)

theorem parameterEvaluation_apply {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (v : Fin m → Fin n → K) (x : Fin m → K) (i : Fin n) :
    parameterEvaluation α v x i = ∑ l, x l * evalVector α (v l) i := by
  unfold parameterEvaluation
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply, evalVector]

theorem parameterEvaluation_surjective_selection {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → K) (hv : LinearIndependent K v) :
    ∃ j : Fin m ↪ Fin n, Function.Bijective (fun t : Fin m → K => fun a : Fin m => parameterEvaluation α v t (j a)) := by
  simpa only [parameterEvaluation_apply] using independent_evaluation_coordinates α hα v hv

theorem normalized_evaluation_basis {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → K) (hv : LinearIndependent K v) :
    ∃ (j : Fin m ↪ Fin n) (w : Fin m → Fin n → K), LinearIndependent K w ∧
      Submodule.span K (Set.range w) = Submodule.span K (Set.range v) ∧
      ∀ i a, evalVector α (w i) (j a) = if i=a then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ := parameterEvaluation_surjective_selection α hα v hv
  let T := Fintype.linearCombination K v
  let P : (Fin m → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun x a => parameterEvaluation α v x (j a)
      map_add' := fun x y => by ext a; simp
      map_smul' := fun r x => by ext a; simp }
  let e := LinearEquiv.ofBijective P hj
  let B := (Pi.basisFun K (Fin m)).map e.symm
  let w := T ∘ B
  refine ⟨j,w,B.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hv)), ?_, ?_⟩
  · rw [show Set.range w = T '' Set.range B from Set.range_comp T B, ← Submodule.map_span,
      B.span_eq, Submodule.map_top]
    exact Fintype.range_linearCombination K v
  · intro i a
    change evalVector α (T (B i)) (j a) = _
    have he : P (B i) = Pi.single i (1:K) := by
      change e (e.symm (Pi.basisFun K (Fin m) i)) = _
      rw [e.apply_symm_apply, Pi.basisFun_apply]
    exact (congrFun he a).trans (by simp [Pi.single_apply, eq_comm])

end MaynardSplitRows

namespace MaynardSplitCounts

open Finset Polynomial MaynardSplitRows MaynardTypeIISelectedRank

theorem independent_map_vectors {F K : Type*} [Field F] [Field K] {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] (φ : F →+* K) (v : I → J → F) (hv : LinearIndependent F v) :
    LinearIndependent K (fun i j => φ (v i j)) := by
  classical
  let M := Matrix.of v
  have h : LinearIndependent F M.row := hv
  obtain ⟨j,hj⟩ := (MaynardTypeIIGeometry.independent_rows_iff_minor M).mp h
  apply (MaynardTypeIIGeometry.independent_rows_iff_minor (M.map φ)).mpr
  refine ⟨j, ?_⟩
  have hmap : ((M.map φ).submatrix id j).det = φ ((M.submatrix id j).det) := (φ.map_det _).symm
  rw [hmap]
  exact (map_ne_zero φ).mpr hj

noncomputable def groundPair {F K : Type*} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    ((Fin m → F) × (Fin m → F)) →ₗ[F] ((Fin m → K) × (Fin m → K)) where
  toFun := fun z => (fun i => algebraMap F K (z.1 i), fun i => algebraMap F K (z.2 i))
  map_add' := fun z w => by ext i <;> simp
  map_smul' := fun c z => by ext i <;> simp [Algebra.smul_def]

private def flatten {F : Type*} [Field F] (m : ℕ) :
    ((Fin m → F) × (Fin m → F)) →ₗ[F] (Fin m ⊕ Fin m → F) where
  toFun := fun x => Sum.elim x.1 x.2
  map_add' := fun _ _ => by ext i; cases i <;> rfl
  map_smul' := fun _ _ => by ext i; cases i <;> rfl

private theorem flatten_injective {F : Type*} [Field F] (m : ℕ) : Function.Injective (flatten (F := F) m) := by
  intro a b h
  apply Prod.ext
  · exact funext (fun i => congrFun h (Sum.inl i))
  · exact funext (fun i => congrFun h (Sum.inr i))

theorem ground_rank_le {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (L : Submodule K ((Fin m → K) × (Fin m → K))) :
    Module.finrank F (Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)) ≤ Module.finrank K L := by
  classical
  let G := Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)
  let B := Module.finBasis F G
  let v := G.subtype ∘ B
  have hv : LinearIndependent F v := B.linearIndependent.map' G.subtype G.ker_subtype
  have hf := hv.map' (flatten m) (LinearMap.ker_eq_bot.mpr (flatten_injective (F := F) m))
  let w := (groundPair (F := F) (K := K) m) ∘ v
  have hflat : LinearIndependent K ((flatten m) ∘ w) := by
    have hh := independent_map_vectors (algebraMap F K) ((flatten m) ∘ v) hf
    convert hh using 1
    funext i j
    cases j <;> rfl
  have hw : LinearIndependent K w := hflat.of_comp (flatten m)
  let z : Fin (Module.finrank F G) → L := fun i => ⟨w i,(B i).property⟩
  have hz : LinearIndependent K z := hw.of_comp L.subtype
  simpa only [Fintype.card_fin] using hz.fintype_card_le_finrank

theorem parameter_constraint_rank {K : Type*} [Field K] {m n : ℕ} (α : Fin n → K)
    (hα : Function.Injective α) (v : Fin m → Fin n → K) (hv : LinearIndependent K v)
    (A B : K[X]) (hAB : A≠0 ∨ B≠0) :
    letI := Classical.decEq K
    Module.finrank K (constraints α (parameterEvaluation α v) A B).ker ≤ m + (GCDMonoid.gcd A B).natDegree := by
  classical
  obtain ⟨j,hj⟩ := parameterEvaluation_surjective_selection α hα v hv
  exact kernel_finrank_le α hα j (parameterEvaluation α v) hj.surjective A B hAB

theorem ground_constraint_rank {F K : Type*} [Field F] [Field K] [Algebra F K] {n m : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → F) (hv : LinearIndependent F v)
    (A B : K[X]) (hAB : A≠0 ∨ B≠0) :
    letI := Classical.decEq K
    let E := parameterEvaluation α (fun i j => algebraMap F K (v i j))
    let L := (constraints α E A B).ker
    Module.finrank F (Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)) ≤
      m+(GCDMonoid.gcd A B).natDegree := by
  classical
  exact (ground_rank_le _).trans (parameter_constraint_rank α hα _ (independent_map_vectors _ v hv) A B hAB)

theorem ground_constraint_count {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] {n m : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → F) (hv : LinearIndependent F v)
    (A B : K[X]) (hAB : A≠0 ∨ B≠0) :
    letI := Classical.decEq K
    let E := parameterEvaluation α (fun i j => algebraMap F K (v i j))
    let L := (constraints α E A B).ker
    Nat.card (Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)) ≤
      (Fintype.card F)^(m+(GCDMonoid.gcd A B).natDegree) := by
  classical
  let E := parameterEvaluation α (fun i j => algebraMap F K (v i j))
  let L := (constraints α E A B).ker
  let G := Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)
  change Nat.card G ≤ _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  exact Nat.pow_le_pow_right Fintype.card_pos (ground_constraint_rank α hα v hv A B hAB)

private theorem gcd_degree_agrees {K : Type*} [Field K] [DecidableEq K] (A B : K[X]) :
    (GCDMonoid.gcd A B).natDegree = (EuclideanDomain.gcd A B).natDegree := by
  apply natDegree_eq_of_degree_eq
  apply degree_eq_degree_of_associated
  apply associated_of_dvd_dvd
  · exact EuclideanDomain.dvd_gcd (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  · exact dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)

theorem gcd_natDegree_map {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (φ : F →+* K) (A B : F[X]) :
    (GCDMonoid.gcd (A.map φ) (B.map φ)).natDegree = (GCDMonoid.gcd A B).natDegree := by
  rw [gcd_degree_agrees, gcd_map, natDegree_map, gcd_degree_agrees]

noncomputable def parameterSolutions {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {n m : ℕ} (α : Fin n → K) (v : Fin m → Fin n → F) (A B : F[X]) :
    Finset ((Fin m → F) × (Fin m → F)) := by
  classical
  let φ := algebraMap F K
  let E := parameterEvaluation α (fun i j => φ (v i j))
  exact Finset.univ.filter fun z => constraints α E (A.map φ) (B.map φ) (groundPair (F := F) (K := K) m z) = 0

theorem parameterSolutions_card {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {n m : ℕ} (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → F)
    (hv : LinearIndependent F v) (A B : F[X]) (hAB : A≠0 ∨ B≠0) :
    letI := Classical.decEq F
    (parameterSolutions α v A B).card ≤ (Fintype.card F)^(m+(GCDMonoid.gcd A B).natDegree) := by
  classical
  let φ := algebraMap F K
  let E := parameterEvaluation α (fun i j => φ (v i j))
  let L := (constraints α E (A.map φ) (B.map φ)).ker
  let G := Submodule.comap (groundPair (F := F) (K := K) m) (L.restrictScalars F)
  have hmap : A.map φ ≠ 0 ∨ B.map φ ≠ 0 := hAB.imp Polynomial.map_ne_zero Polynomial.map_ne_zero
  have h : Nat.card G ≤ (Fintype.card F)^(m+(GCDMonoid.gcd A B).natDegree) := by
    have H := ground_constraint_count α hα v hv (A.map φ) (B.map φ) hmap
    rw [gcd_natDegree_map] at H
    exact H
  have hm (z : (Fin m → F) × (Fin m → F)) : z ∈ parameterSolutions α v A B ↔ z ∈ G := by
    change z ∈ (Finset.univ.filter (fun z => constraints α E (A.map φ) (B.map φ) (groundPair (F := F) (K := K) m z)=0)) ↔ _
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    rfl
  have e : ↥(parameterSolutions α v A B) ≃ G := Equiv.subtypeEquivRight hm
  have hc := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc.le.trans h

theorem mod_p_parameterSolutions_card (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {n m : ℕ} (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → ZMod p)
    (hv : LinearIndependent (ZMod p) v) (A B : (ZMod p)[X]) (hAB : A ≠ 0 ∨ B ≠ 0) :
    letI := Classical.decEq (ZMod p)
    (parameterSolutions α v A B).card ≤ p^(m+(GCDMonoid.gcd A B).natDegree) := by
  simpa only [ZMod.card] using parameterSolutions_card α hα v hv A B hAB

end MaynardSplitCounts
