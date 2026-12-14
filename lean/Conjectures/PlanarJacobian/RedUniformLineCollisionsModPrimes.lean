import Mathlib
import Conjectures.PlanarJacobian.RedFixedDegreePrimeReductions
import Conjectures.PlanarJacobian.SingleLineTheorem

/-
Statement from L-planar-jacobian-red-uniform-line-collisions-mod-primes.
We use RedFixedDegreePrimeReductions (406ddbcfe) and SingleLineTheorem
(f446fca29), both by 384615666, and the bounded monomial indexing idea of
zhenlongyuan's BoundedCollisionIdeal (d0856c60d). The passage to a field
quotient of the product and back supplies uniformity in the line and prime.
See also the normalization credits below. License: Apache-2.0.
-/

noncomputable section
namespace ULine
open MvPolynomial

def jac {K : Type} [CommRing K] (F : Fin 2 → MvPolynomial (Fin 2) K) :=
  pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)

def collide {K U : Type} [CommRing K] [CommRing U] (f : K →+* U)
    (F : Fin 2 → MvPolynomial (Fin 2) K) (a v : Fin 2 → K) : Prop :=
  ∃ s t : U, s ≠ t ∧ ∀ i,
    eval (fun j => f (a j) + s * f (v j)) (map f (F i)) =
      eval (fun j => f (a j) + t * f (v j)) (map f (F i))

def bad (D : ℕ) : Prop :=
  ∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
    (∀ i, (F i).totalDegree ≤ D) ∧ IsUnit (jac F) ∧ ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X

def lines (D : ℕ) : Prop :=
  ∃ r B : ℕ, 0 < r ∧ ∀ (q : ℕ) [Fact q.Prime], B < q →
    let K := GaloisField q r
    let lift := algebraMap (ZMod q) K
    ∃ G : Fin 2 → MvPolynomial (Fin 2) K,
      (∀ i, (G i).totalDegree ≤ D) ∧ jac G = 1 ∧
      ∀ a v : Fin 2 → ZMod q, v ≠ 0 → ∃ s t : K, s ≠ t ∧
        ∀ i, eval (fun j => lift (a j) + s * lift (v j)) (G i) =
          eval (fun j => lift (a j) + t * lift (v j)) (G i)

end ULine
end

namespace ULine
open MvPolynomial
open scoped Matrix

-- Adapted under Apache-2.0 from zhenlongyuan's AffineNormalization
-- (fac4978418b7006bcc6cc29fdec0ba61f48b4bee) and king-ty's CollisionNormalization
-- (94bfeb0f8f563d0f30bf04b90c43ae33b6688c84). Only the normalization of a
-- given collision is needed, and it works over fields in any characteristic.
private theorem normalize_chart {k : Type} [Field k] (d : ℕ)
    (F : Fin 2 → MvPolynomial (Fin 2) k) (hd : ∀ i, (F i).totalDegree ≤ d)
    (hF : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hc : ∀ i, eval (![1,0] : Fin 2 → k) (F i) = eval (0 : Fin 2 → k) (F i)) :
    ∃ N : Fin 2 → MvPolynomial (Fin 2) k,
      (∀ i, (N i).totalDegree ≤ d ∧ constantCoeff (N i) = 0 ∧
        eval (![1,0] : Fin 2 → k) (N i) = 0) ∧
      (∀ i j, constantCoeff (pderiv j (N i)) = if i = j then 1 else 0) ∧
      pderiv 0 (N 0) * pderiv 1 (N 1) - pderiv 1 (N 0) * pderiv 0 (N 1) = 1 := by
  classical
  let A := MvPolynomial (Fin 2) k
  let J : A → A → A := fun P Q =>
    pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
  let M : Matrix (Fin 2) (Fin 2) k := fun i j => constantCoeff (pderiv j (F i))
  let N : Fin 2 → A := fun i =>
    ∑ j : Fin 2, C ((M⁻¹) i j) * (F j - C (constantCoeff (F j)))
  let D : Matrix (Fin 2) (Fin 2) A := fun i j => pderiv j (F i)
  have hDetD : D.det = J (F 0) (F 1) := by
    rw [Matrix.det_fin_two]
  have hDetM : M.det = constantCoeff D.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp [M, D]
  have hDu : IsUnit D.det := hDetD ▸ hF
  have hMu : IsUnit M.det := hDetM ▸ hDu.map constantCoeff
  have hConst : D.det = C M.det := by
    obtain ⟨a, _, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hDu
    simp [hDetM, ha]
  let Dnorm : Matrix (Fin 2) (Fin 2) A := fun i j => pderiv j (N i)
  let L : Matrix (Fin 2) (Fin 2) A := (M⁻¹).map C
  have hDnorm : Dnorm = L * D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp [Dnorm, N, D, L]

  refine ⟨N, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, by simp [N], ?_⟩
    · apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub_C_le ..).trans (hd j)
    · have he : ∀ j, eval (![1,0] : Fin 2 → k) (F j) = constantCoeff (F j) := by
        simpa only [MvPolynomial.eval_zero] using hc
      simp [N, he]
  · intro i j
    change constantCoeff (Dnorm i j) = _
    rw [hDnorm]
    calc
      constantCoeff ((L * D) i j) = (M⁻¹ * M) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [M, D, L]
      _ = _ := by simp [Matrix.nonsing_inv_mul _ hMu, Matrix.one_apply]
  · change J (N 0) (N 1) = 1
    have hDetNorm : Dnorm.det = J (N 0) (N 1) := by
      rw [Matrix.det_fin_two]
    have hDetMap : L.det = C (M⁻¹).det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp [L]
    rw [← hDetNorm, hDnorm, Matrix.det_mul, hDetMap, hConst, ← map_mul,
      Matrix.det_nonsing_inv_mul_det _ hMu, map_one]

-- The reverse implication of 384615666's RedFixedDegreePrimeReductions
-- (406ddbcfe0ae4c85346af0e0a290531a170cd911) requires just one chart per prime.
theorem backward (D : ℕ) (hD : 1 ≤ D) (h : lines D) : bad D := by
  classical
  obtain ⟨r, B, hr, hall⟩ := h
  apply (Conjectures.PlanarJacobian.RedFixedDegreePrimeReductions D hD).2.mpr
  refine ⟨r, B, hr, ?_⟩
  intro q hq hB
  obtain ⟨F, hd, hJ, hc⟩ := hall q hB
  let K := GaloisField q r
  have hv : (![1, 0] : Fin 2 → ZMod q) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 0 : (1 : ZMod q) = 0)
  obtain ⟨s, t, hst, he⟩ := hc 0 ![1,0] hv
  have axis (z : K) :
      (fun j : Fin 2 => algebraMap (ZMod q) K ((0 : Fin 2 → ZMod q) j) +
        z * algebraMap (ZMod q) K ((![1, 0] : Fin 2 → ZMod q) j)) = ![z, 0] := by
    funext j
    fin_cases j <;> simp
  have collision (i : Fin 2) :
      eval (![s,0] : Fin 2 → K) (F i) = eval (![t,0] : Fin 2 → K) (F i) := by
    rw [← axis s, ← axis t]
    exact he i
  obtain ⟨H, hdH, hJH, hzero, hone⟩ :=
    CollisionInput.normalize_input F s t hst D hd (show IsUnit (jac F) by rw [hJ]; exact isUnit_one)
  exact normalize_chart D H hdH hJH fun i =>
    (hone i).trans ((collision i).symm.trans (hzero i).symm)

end ULine

namespace ULine
open MvPolynomial

open Polynomial in
private theorem extension (q m i : ℕ) [Fact q.Prime] (hm : 0 < m) :
    ∃ f : GaloisField q m →ₐ[ZMod q] GaloisField q (m * i.factorial),
      ∀ p : Polynomial (GaloisField q m), 0 < p.natDegree → p.natDegree ≤ i →
        ∃ x, p.eval₂ f.toRingHom x = 0 := by
  let E := GaloisField q m
  let L := GaloisField q (m * i.factorial)
  have hE : Module.finrank (ZMod q) E = m := GaloisField.finrank _ hm.ne'
  have hL : Module.finrank (ZMod q) L = m * i.factorial :=
    GaloisField.finrank _ (Nat.mul_pos hm (Nat.factorial_pos _)).ne'
  have hd : Module.finrank (ZMod q) E ∣ Module.finrank (ZMod q) L := by
    rw [hE, hL]
    exact dvd_mul_right _ _
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower (ZMod q) E L := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have hr : Module.finrank E L = i.factorial := by
    have ht := Module.finrank_mul_finrank (ZMod q) E L
    rw [hE, hL] at ht
    exact Nat.eq_of_mul_eq_mul_left hm ht
  refine ⟨f, ?_⟩
  intro p hp hi
  obtain ⟨r, hir, hdv⟩ := exists_irreducible_of_natDegree_pos hp
  let : Fact (Irreducible r) := ⟨hir⟩
  have hdim : Module.finrank E (AdjoinRoot r) = r.natDegree :=
    finrank_quotient_span_eq_natDegree (f := r)
  have hdiv : Module.finrank E (AdjoinRoot r) ∣ Module.finrank E L := by
    rw [hdim, hr]
    exact Nat.dvd_factorial hir.natDegree_pos
      ((natDegree_le_of_dvd hdv (ne_zero_of_natDegree_gt hp)).trans hi)
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdiv
  refine ⟨φ (AdjoinRoot.root r), ?_⟩
  have ha := aeval_eq_zero_of_dvd_aeval_eq_zero hdv (AdjoinRoot.aeval_algHom_eq_zero r φ)
  rw [Polynomial.aeval_def] at ha
  exact ha

private theorem counterAt (D : ℕ) (hD : 1 ≤ D) (hb : bad D) (hl : ¬ lines D) (i : ℕ) :
    ∃ (E L : Type) (_ : Field E) (_ : Field L)
      (u : E →+* L) (F : Fin 2 → MvPolynomial (Fin 2) E) (a v : Fin 2 → E),
      (∀ n : ℕ, 0 < n → n ≤ i → (n : E) ≠ 0) ∧
      (∀ p : Polynomial E, 0 < p.natDegree → p.natDegree ≤ i →
        ∃ x : L, p.eval₂ u x = 0) ∧
      (∀ j, (F j).totalDegree ≤ D) ∧ jac F = 1 ∧
      (∀ j, constantCoeff (F j) = 0 ∧ eval (![1,0] : Fin 2 → E) (F j) = 0) ∧
      v ≠ 0 ∧ ¬ collide u F a v := by
  classical
  obtain ⟨m, B, hm, charts⟩ :=
    (Conjectures.PlanarJacobian.RedFixedDegreePrimeReductions D hD).2.mp hb
  by_contra hh
  apply hl
  refine ⟨m*i.factorial, max B i, Nat.mul_pos hm (Nat.factorial_pos _), ?_⟩
  intro q hq hq'
  obtain ⟨F, hF, _, hJ⟩ := charts q (by omega)
  obtain ⟨f, hroot⟩ := extension q m i hm
  let E := GaloisField q m
  let L := GaloisField q (m*i.factorial)
  refine ⟨fun j => map f.toRingHom (F j), fun j =>
    by unfold totalDegree; rw [support_map_of_injective _ f.toRingHom.injective]; exact (hF j).1, ?_, ?_⟩
  · have he := congrArg (map f.toRingHom) hJ
    simpa only [jac, map_sub, map_mul, map_one, pderiv_map] using he
  · intro a v hv
    let lift := algebraMap (ZMod q) E
    by_contra hn
    apply hh
    refine ⟨E, L, inferInstance, inferInstance, f.toRingHom, F, lift ∘ a, lift ∘ v,
      ?_, hroot, (fun j => (hF j).1), hJ, (fun j => (hF j).2), ?_, ?_⟩
    · intro n hn hi he
      have := Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff E q n).mp he)
      omega
    · intro he
      apply hv
      funext j
      apply lift.injective
      exact (congrFun he j).trans (map_zero lift).symm
    · intro hc
      apply hn
      simpa only [collide, Function.comp_apply, lift, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes] using hc

theorem counter (D : ℕ) (hD : 1 ≤ D) (hb : bad D) (hl : ¬ lines D) :
    ∃ (E L : ℕ → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Field (L i))
      (u : ∀ i, E i →+* L i)
      (F : ∀ i, Fin 2 → MvPolynomial (Fin 2) (E i))
      (a v : ∀ i, Fin 2 → E i),
      (∀ i n : ℕ, 0 < n → n ≤ i → (n : E i) ≠ 0) ∧
      (∀ i (p : Polynomial (E i)), 0 < p.natDegree → p.natDegree ≤ i →
        ∃ x : L i, p.eval₂ (u i) x = 0) ∧
      (∀ i j, (F i j).totalDegree ≤ D) ∧
      (∀ i, jac (F i) = 1) ∧
      (∀ i j, constantCoeff (F i j) = 0 ∧ eval (![1,0] : Fin 2 → E i) (F i j) = 0) ∧
      (∀ i, v i ≠ 0) ∧
      (∀ i, ¬ collide (u i) (F i) (a i) (v i)) := by
  classical
  choose E L fe fl u F a v h using counterAt D hD hb hl
  exact ⟨E, L, fe, fl, u, F, a, v, fun i => (h i).1, fun i => (h i).2.1,
    fun i => (h i).2.2.1, fun i => (h i).2.2.2.1,
    fun i => (h i).2.2.2.2.1, fun i => (h i).2.2.2.2.2.1,
    fun i => (h i).2.2.2.2.2.2⟩

end ULine

namespace ULine
open MvPolynomial

private theorem simpleLift {K U E : Type} [Field K] [CharZero K]
    [Field U] [Field E] [Algebra K E] [FiniteDimensional K E] (f : K →+* U)
    (hr : ∀ p : Polynomial K, 0 < p.natDegree → ∃ x : U, p.eval₂ f x = 0) :
    ∃ g : E →+* U, g.comp (algebraMap K E) = f := by
  let : Algebra K U := f.toAlgebra
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K E
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨u,hu⟩ := hr _ (minpoly.natDegree_pos hi)
  let h : AdjoinRoot (minpoly K x) →ₐ[K] U :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId K U) u hu
  have he : AdjoinRoot (minpoly K x) ≃ₐ[K] E := by
    have e := IntermediateField.adjoinRootEquivAdjoin K hi
    rw [hx] at e
    exact e.trans IntermediateField.topEquiv
  let g := h.comp he.symm.toAlgHom
  exact ⟨g.toRingHom, RingHom.ext fun z => g.commutes z⟩

private theorem moveEval {K E T : Type} [Field K] [Field E] [Field T]
    (f : K →+* E) (g : E →+* T) (h : K →+* T) (eq : g.comp f = h)
    (a v : Fin 2 → K) (s : E) (P : MvPolynomial (Fin 2) K) :
    g (eval (fun j => f (a j) + s * f (v j)) (map f P)) =
    eval (fun j => h (a j) + g s * h (v j)) (map h P) := by
  subst h
  rw [map_eval, map_map]
  simp only [Function.comp_def, map_add, map_mul, RingHom.comp_apply]

private theorem moveDown {K U T : Type} [Field K] [CharZero K] [Field U] [Field T]
    [Algebra K T] [Algebra.IsAlgebraic K T] (f : K →+* U)
    (hr : ∀ p : Polynomial K, 0 < p.natDegree → ∃ x : U, p.eval₂ f x = 0)
    (F : Fin 2 → MvPolynomial (Fin 2) K) (a v : Fin 2 → K)
    (hc : collide (algebraMap K T) F a v) : collide f F a v := by
  obtain ⟨s,t,hst,he⟩ := hc
  let E := IntermediateField.adjoin K ({s,t} : Set T)
  let : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let x : E := ⟨s, IntermediateField.subset_adjoin K _ (by simp)⟩
  let y : E := ⟨t, IntermediateField.subset_adjoin K _ (by simp)⟩
  obtain ⟨g,hg⟩ := simpleLift (E := E) f hr
  refine ⟨g x, g y, fun eq => hst (congrArg Subtype.val (g.injective eq)), fun i => ?_⟩
  rw [← moveEval _ g f hg a v x, ← moveEval _ g f hg a v y]
  apply congrArg g
  apply (algebraMap E T).injective
  have h : (algebraMap E T).comp (algebraMap K E) = algebraMap K T :=
    (IsScalarTower.algebraMap_eq K E T).symm
  rw [moveEval _ _ _ h, moveEval _ _ _ h]
  exact he i

private theorem noInverse {T : Type} [Field T] (P : Fin 2 → MvPolynomial (Fin 2) T)
    (h : ∀ i, eval 0 (P i) = eval (![1,0] : Fin 2 → T) (P i))
    (G : Fin 2 → MvPolynomial (Fin 2) T) (hinv : (fun i => bind₁ P (G i)) = X) :
    False := by
  have he : (eval 0).comp (bind₁ P).toRingHom =
      (eval (![1,0] : Fin 2 → T)).comp (bind₁ P).toRingHom := by
    ext i
    all_goals simp
    simpa only [eval_zero] using h i
  have h0 := DFunLike.congr_fun he (G 0)
  change eval 0 (bind₁ P (G 0)) = eval (![1,0] : Fin 2 → T) (bind₁ P (G 0)) at h0
  have eq : bind₁ P (G 0) = X 0 := congrFun hinv 0
  simp [eq] at h0

theorem descend {K U : Type} [Field K] [CharZero K] [Field U] (f : K →+* U)
    (hr : ∀ p : Polynomial K, 0 < p.natDegree → ∃ x : U, p.eval₂ f x = 0)
    (F : Fin 2 → MvPolynomial (Fin 2) K) (hJ : jac F = 1)
    (hc : ∀ i, constantCoeff (F i) = 0 ∧ eval (![1,0] : Fin 2 → K) (F i) = 0)
    (a v : Fin 2 → K) (hv : v ≠ 0) : collide f F a v := by
  let T := AlgebraicClosure K
  let l := algebraMap K T
  let P := fun i => map l (F i)
  have hJT : jac P = 1 := by
    simpa only [P,jac,pderiv_map,map_sub,map_mul,map_one] using congrArg (map l) hJ
  have hv' : l ∘ v ≠ 0 := by
    intro h
    apply hv
    funext i
    apply l.injective
    simpa using congrFun h i
  apply moveDown (T := T) f hr
  by_contra hn
  have h := Conjectures.PlanarJacobian.SingleLineTheorem T P (l ∘ a) (l ∘ v) hv'
    (show IsUnit (jac P) by rw [hJT]; exact isUnit_one)
  obtain ⟨G,hinv,_⟩ := h (fun s t e => by
    by_contra hs
    exact hn ⟨s,t,hs,fun i => congrFun e i⟩)
  apply noInverse P _ G hinv
  intro i
  have he : l ∘ (![1,0] : Fin 2 → K) = ![1,0] := by funext j; fin_cases j <;> simp
  change eval 0 (map l (F i)) = eval (![1,0] : Fin 2 → T) (map l (F i))
  rw [eval_zero, constantCoeff_map, ← he, ← map_eval, (hc i).1, (hc i).2]

end ULine

namespace ULine
open MvPolynomial

-- The degree cutoff, as in BoundedCollisionIdeal, gives a common finite
-- set of monomials, so all fibers can be lifted over the direct product.
theorem pack {D : ℕ} (E : ℕ → Type) [∀ i, Field (E i)]
    (F : ∀ i, Fin 2 → MvPolynomial (Fin 2) (E i)) (hd : ∀ i j, (F i j).totalDegree ≤ D)
    (hj : ∀ i, jac (F i) = 1) (hc : ∀ i j, constantCoeff (F i j) = 0 ∧
      eval (![1,0] : Fin 2 → E i) (F i j) = 0) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) (∀ i, E i),
      (∀ i j, map (Pi.evalRingHom E i) (P j) = F i j) ∧ jac P = 1 ∧
      ∀ j, constantCoeff (P j) = 0 ∧ eval (![1,0] : Fin 2 → ∀ i, E i) (P j) = 0 := by
  classical
  let S := {e : Fin 2 →₀ ℕ // e.degree ≤ D}
  let : Fintype S := (Finsupp.finite_of_degree_le D).fintype
  let P : Fin 2 → MvPolynomial (Fin 2) (∀ i, E i) :=
    fun j => ∑ e : S, monomial e.val (fun i => (F i j).coeff e.val)
  have hp (i : ℕ) (j : Fin 2) : map (Pi.evalRingHom E i) (P j) = F i j := by
    ext d
    simp only [P, map_sum, map_monomial, Pi.evalRingHom_apply, coeff_sum]
    by_cases he : d.degree ≤ D
    · let a : S := ⟨d,he⟩
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · simp [a]
      · intro e _ hne
        have h : e.val ≠ d := fun eq => hne (Subtype.ext eq)
        simp [h]
    · have hz : (F i j).coeff d = 0 := by
        by_contra h
        exact he ((le_totalDegree (mem_support_iff.mpr h)).trans (hd i j))
      rw [hz]
      apply Finset.sum_eq_zero
      intro e _
      have h : e.val ≠ d := fun eq => he (eq ▸ e.property)
      simp [h]
  refine ⟨P, hp, ?_, fun j => ⟨?_,?_⟩⟩
  · ext d i
    have eq : map (Pi.evalRingHom E i) (jac P) = map (Pi.evalRingHom E i) 1 := by
      simp only [jac,map_sub,map_mul,← pderiv_map,hp,map_one]
      exact hj i
    simpa only [coeff_map, Pi.evalRingHom_apply] using congrArg (fun z : MvPolynomial (Fin 2) (E i) => z.coeff d) eq
  · funext i
    change Pi.evalRingHom E i (constantCoeff (P j)) = 0
    rw [← constantCoeff_map,hp]
    exact (hc i j).1
  · funext i
    change Pi.evalRingHom E i (eval (![1,0] : Fin 2 → ∀ i, E i) (P j)) = 0
    have he : (Pi.evalRingHom E i) ∘ (![1,0] : Fin 2 → ∀ i, E i) =
        (![1,0] : Fin 2 → E i) := by funext k; fin_cases k <;> simp
    rw [map_eval,hp,he]
    exact (hc i j).2

end ULine

noncomputable section
namespace ULine

-- A field quotient of the product that kills all eventually zero sequences.
private theorem field_quotient (L : ℕ → Type) [∀ i, Field (L i)] :
    ∃ (U : Type) (_ : Field U) (π : (∀ i, L i) →+* U), Function.Surjective π ∧
      ∀ x : (∀ i, L i), (∃ N, ∀ i ≥ N, x i = 0) → π x = 0 := by
  let S := {x : ∀ i, L i | ∃ N, ∀ i ≥ N, x i = 0}
  let I := Ideal.span S
  have hI (x : ∀ i, L i) (hx : x ∈ I) : x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine ⟨max m n, fun i hi => ?_⟩
      simp [hm i (by omega), hn i (by omega)]
    | smul a b _ hb =>
      obtain ⟨n, hn⟩ := hb
      refine ⟨n, fun i hi => ?_⟩
      simp [hn i hi]
  have hp : I ≠ ⊤ := by
    intro he
    have ho : (1 : ∀ i, L i) ∈ I := he.symm ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := hI _ ho
    exact one_ne_zero (hn n le_rfl)
  obtain ⟨M, hm, hIM⟩ := Ideal.exists_le_maximal I hp
  let := Ideal.Quotient.field M
  exact ⟨_, inferInstance, Ideal.Quotient.mk M, Ideal.Quotient.mk_surjective,
    fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span hx))⟩

variable {E L : ℕ → Type} [∀ i, Field (E i)] [∀ i, Field (L i)]
    {U : Type} [Field U]

private theorem range_field (g : (∀ i, E i) →+* U) : IsField g.range := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective a
  refine ⟨g.rangeRestrict x⁻¹, ?_⟩
  apply mul_left_cancel₀ ha
  rw [mul_one, ← map_mul, ← map_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply, Pi.inv_apply]
  by_cases h : x i = 0 <;> simp [h]

private theorem char_zero (g : (∀ i, E i) →+* U)
    (hfin : ∀ x : (∀ i, E i), (∃ N, ∀ i ≥ N, x i = 0) → g x = 0)
    (hc : ∀ i n : ℕ, 0 < n → n ≤ i → (n : E i) ≠ 0) : CharZero g.range := by
  have hne (n : ℕ) (hn : 0 < n) : (n : g.range) ≠ 0 := by
    intro h
    have hx : g (n : ∀ i, E i) = 0 := by
      have hr : g.rangeRestrict (n : ∀ i, E i) = 0 := by rw [map_natCast, h]
      exact congrArg Subtype.val hr
    have hz := hfin ((n : ∀ i, E i) * (n : ∀ i, E i)⁻¹ - 1) (by
      refine ⟨n, fun i hi => ?_⟩
      simp [hc i n hn hi])
    rw [map_sub, map_mul, hx, zero_mul, map_one] at hz
    exact zero_ne_one (sub_eq_zero.mp hz)
  constructor
  intro a b h
  rcases lt_trichotomy a b with hl | e | hg
  · exact (hne (b-a) (by omega) (by rw [Nat.cast_sub hl.le, h, sub_self])).elim
  · exact e
  · exact (hne (a-b) (by omega) (by rw [Nat.cast_sub hg.le, h, sub_self])).elim

private theorem joint (π : (∀ i, L i) →+* U) (x y z : ∀ i, L i)
    (hx : π x = 0) (hy : π y = 0)
    (h : ∀ i, x i = 0 → y i = 0 → z i = 0) : π z = 0 := by
  have he : z * (1 - x * x⁻¹) * (1 - y * y⁻¹) = 0 := by
    funext i
    by_cases ha : x i = 0
    · by_cases hb : y i = 0
      · simp [h i ha hb]
      · simp [hb]
    · simp [ha]
  simpa only [map_mul, map_sub, map_one, map_zero, hx, hy, zero_mul, sub_zero, mul_one]
    using congrArg π he

end ULine
end

noncomputable section
namespace ULine

variable {E L : ℕ → Type} [∀ i, Field (E i)] [∀ i, Field (L i)]
    {K U : Type} [Field K] [Field U]

private def embed (u : ∀ i, E i →+* L i) : (∀ i, E i) →+* (∀ i, L i) :=
  RingHom.pi fun i => (u i).comp (Pi.evalRingHom E i)

-- A root of a polynomial in the quotient is obtained by lifting its
-- coefficients and solving in all sufficiently large components where
-- the selected leading coefficient survives.
private theorem roots (u : ∀ i, E i →+* L i)
    (hr : ∀ i (p : Polynomial (E i)), 0 < p.natDegree → p.natDegree ≤ i →
        ∃ x : L i, p.eval₂ (u i) x = 0)
    (π : (∀ i, L i) →+* U) (g : (∀ i, E i) →+* K) (f : K →+* U)
    (hπ : ∀ x : (∀ i, L i), (∃ N, ∀ i ≥ N, x i = 0) → π x = 0)
    (hg : Function.Surjective g) (hc : f.comp g = π.comp (embed u))
    (p : Polynomial K) (hp : 0 < p.natDegree) : ∃ x : U, p.eval₂ f x = 0 := by
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ hg p
  let d := (P.map g).natDegree
  let c := P.coeff d
  have hgc : g c ≠ 0 := by
    rw [show g c = (P.map g).coeff d by rw [Polynomial.coeff_map],
      Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hp)
  have hpc : π (embed u c) ≠ 0 := by
    change (π.comp (embed u)) c ≠ 0
    rw [← hc, RingHom.comp_apply]
    exact (map_ne_zero f).mpr hgc
  have solve : ∀ i, ∃ x : L i, P.natDegree ≤ i →
      u i (c i) * (P.map (Pi.evalRingHom E i)).eval₂ (u i) x = 0 := by
    intro i
    by_cases hi : P.natDegree ≤ i
    · by_cases hz : c i = 0
      · exact ⟨0, fun _ => by rw [hz, map_zero, zero_mul]⟩
      have hd : d ≤ (P.map (Pi.evalRingHom E i)).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hz)
      obtain ⟨x,hx⟩ := hr i _ (hp.trans_le hd) (Polynomial.natDegree_map_le.trans hi)
      exact ⟨x, fun _ => by rw [hx, mul_zero]⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using solve
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂]
  apply (mul_eq_zero.mp (show π (embed u c) * π (P.eval₂ (embed u) x) = 0 from ?_)).resolve_left hpc
  rw [← map_mul]
  apply hπ
  refine ⟨P.natDegree, fun i hi => ?_⟩
  change u i (c i) * Pi.evalRingHom L i (P.eval₂ (embed u) x) = 0
  rw [Polynomial.hom_eval₂]
  have he := hx i hi
  rw [Polynomial.eval₂_map] at he
  exact he

end ULine
end

noncomputable section
namespace ULine
open MvPolynomial
variable {E L : ℕ → Type} [∀ i, Field (E i)] [∀ i, Field (L i)]
    {K U : Type} [Field K] [Field U]

private theorem return_collision (u : ∀ i, E i →+* L i)
    (π : (∀ i, L i) →+* U) (g : (∀ i, E i) →+* K) (f : K →+* U)
    (hπ : Function.Surjective π) (hc : f.comp g = π.comp (embed u))
    (P : Fin 2 → MvPolynomial (Fin 2) (∀ i, E i)) (a v : Fin 2 → ∀ i, E i)
    (h : collide f (fun j => map g (P j)) (g ∘ a) (g ∘ v)) :
    ∃ i, collide (u i) (fun j => map (Pi.evalRingHom E i) (P j))
      (fun j => a j i) (fun j => v j i) := by
  obtain ⟨s,t,hne,he⟩ := h
  obtain ⟨s,rfl⟩ := hπ s
  obtain ⟨t,rfl⟩ := hπ t
  let w (x : ∀ i, L i) (j : Fin 2) : ∀ i, L i := embed u (a j) + x * embed u (v j)
  let d (j : Fin 2) : ∀ i, L i := eval₂ (embed u) (w s) (P j) - eval₂ (embed u) (w t) (P j)
  have hd (j : Fin 2) : π (d j) = 0 := by
    have hj := he j
    have hh (x) : f (g x) = π (embed u x) := DFunLike.congr_fun hc x
    simp only [eval_map, eval₂_map, hc, Function.comp_apply, hh] at hj
    dsimp only [d]
    rw [map_sub, sub_eq_zero, hom_eval₂, hom_eval₂]
    simpa only [w, map_add, map_mul] using hj
  by_contra! hn
  apply hne
  rw [← sub_eq_zero, ← map_sub]
  apply joint π (d 0) (d 1) _ (hd 0) (hd 1)
  intro i h0 h1
  rw [Pi.sub_apply, sub_eq_zero]
  by_contra hi
  apply hn i
  refine ⟨s i,t i,hi,fun j => ?_⟩
  have hj : d j i = 0 := by fin_cases j <;> assumption
  change Pi.evalRingHom L i (eval₂ (embed u) (w s) (P j) -
    eval₂ (embed u) (w t) (P j)) = 0 at hj
  rw [map_sub, sub_eq_zero, hom_eval₂, hom_eval₂] at hj
  rw [eval_map, eval_map, eval₂_map, eval₂_map]
  exact hj

end ULine
end

namespace ULine
open MvPolynomial

-- A failure of uniformity gives a sequence of lines avoiding collisions.
-- The base field inside the quotient of the product then has characteristic
-- zero. A collision over a finite extension descends into the quotient,
-- and two simultaneous coordinate equations give a collision in one fiber.
private theorem forward (D : ℕ) (hD : 1 ≤ D) (hb : bad D) : lines D := by
  classical
  by_contra hl
  obtain ⟨E,L,fe,fl,u,F,a,v,hChar,hr,hd,hj,hc,hv,hn⟩ := counter D hD hb hl
  obtain ⟨P, hP, hJ, hC⟩ := pack E F hd hj hc
  obtain ⟨U, fu, π, hπ, hfin⟩ := field_quotient L
  let φ := π.comp (embed u)
  let g := φ.rangeRestrict
  let f := φ.range.subtype
  have hf : ∀ x : (∀ i, E i), (∃ N, ∀ i ≥ N, x i = 0) → φ x = 0 := by
    rintro x ⟨N,hN⟩
    apply hfin (embed u x)
    refine ⟨N, fun i hi => ?_⟩
    change u i (x i) = 0
    rw [hN i hi, map_zero]
  let _ : Field φ.range := (range_field φ).toField
  let _ : CharZero φ.range := char_zero φ hf hChar
  have he : f.comp g = π.comp (embed u) := rfl
  have hr' := roots u hr π g f hfin φ.rangeRestrict_surjective he
  let A : Fin 2 → ∀ i, E i := fun j i => a i j
  let V : Fin 2 → ∀ i, E i := fun j i => v i j
  have hV : g ∘ V ≠ 0 := by
    intro hz
    have hzero : g (1 : ∀ i, E i) = 0 := by
      apply joint g (V 0) (V 1) _ (congrFun hz 0) (congrFun hz 1)
      intro i h0 h1
      exfalso
      apply hv i
      funext j
      fin_cases j <;> assumption
    exact one_ne_zero ((map_one g).symm.trans hzero)
  have hJ' : jac (fun j => map g (P j)) = 1 := by
    simpa only [jac,pderiv_map,map_sub,map_mul,map_one] using congrArg (map g) hJ
  have hC' : ∀ j, constantCoeff (map g (P j)) = 0 ∧
      eval (![1,0] : Fin 2 → φ.range) (map g (P j)) = 0 := by
    intro j
    have h10 : g ∘ (![1,0] : Fin 2 → ∀ i, E i) = ![1,0] := by
      funext k
      fin_cases k <;> simp
    rw [constantCoeff_map, (hC j).1, map_zero, ← h10, ← map_eval, (hC j).2, map_zero]
    exact ⟨rfl,rfl⟩
  have hco := descend f hr' _ hJ' hC' (g ∘ A) _ hV
  obtain ⟨i,hi⟩ := return_collision u π g f hπ he P A V hco
  apply hn i
  have heq : (fun j => map (Pi.evalRingHom E i) (P j)) = F i := funext (hP i)
  rw [heq] at hi
  exact hi

end ULine

theorem Conjectures.PlanarJacobian.RedUniformLineCollisionsModPrimes : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ D : ℕ, 1 ≤ D →
    let badD := ∃ F : Fin 2 → A,
      (∀ i, (F i).totalDegree ≤ D) ∧ IsUnit (J (F 0) (F 1)) ∧ ¬ Inv F
    (badD ↔ ∃ r B : ℕ, 0 < r ∧ ∀ (q : ℕ) [Fact q.Prime], B < q →
      let K := GaloisField q r
      let lift := algebraMap (ZMod q) K
      ∃ G : Fin 2 → MvPolynomial (Fin 2) K,
        (∀ i, (G i).totalDegree ≤ D) ∧
        MvPolynomial.pderiv 0 (G 0) * MvPolynomial.pderiv 1 (G 1) -
          MvPolynomial.pderiv 1 (G 0) * MvPolynomial.pderiv 0 (G 1) = 1 ∧
        ∀ a v : Fin 2 → ZMod q, v ≠ 0 → ∃ s t : K, s ≠ t ∧
          ∀ i, MvPolynomial.eval (fun j => lift (a j) + s * lift (v j)) (G i) =
            MvPolynomial.eval (fun j => lift (a j) + t * lift (v j)) (G i))) := by
  classical
  dsimp only
  intro D hD
  exact ⟨ULine.forward D hD, ULine.backward D hD⟩
