import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Splitting
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Linear Factorization of the Chow Form and Integrality of Generic Points

Over a char-0 PID `R₀`, for an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m`,
we establish:
1. Cayley-Hamilton annihilator `G_CH ∈ ker phiChow` monic of `X_{m, 0}`-degree `d = [L₁ : E₁]`
   (up to a nonzero scalar in `R₁`).
2. `chowForm_splits`:
   `evalRowsLtOmega (chowForm h𝔭 hdim) = C (algebraMap R₁ Ω (chowLead h𝔭 hdim)) * ∏_σ (∑_k X_k β_σ(k))`.
3. `chowLead_ne_zero`, `chowDeg_eq_finrank`, `chowDeg_pos`.
4. `chowLead_mul_betaPoint_isIntegral`: `algebraMap R₁ Ω (chowLead h𝔭 hdim) * β_σ(k)` is integral
   over `R₁` for every `σ : L₁ →ₐ[E₁] Ω` and `k : Fin 4`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section LinearFactors

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

/-- Evaluate rows `< m` into `Ω = AlgebraicClosure (E₁ R₀ m)` and keep row `m` as `X 0, X 1, X 2, X 3`. -/
noncomputable def evalRowsLtOmega (R₀ : Type u) [CommRing R₀] [IsDomain R₀] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀] MvPolynomial (Fin 4) (Omega R₀ m) :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
    Fin.lastCases (MvPolynomial.X p.2)
      (fun j => MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j, p.2)))) p.1

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
lemma evalRowsLtOmega_C (m : ℕ) (c : R₀) :
    evalRowsLtOmega R₀ m (MvPolynomial.C c) = MvPolynomial.C (algebraMap R₀ (Omega R₀ m) c) := by
  rw [evalRowsLtOmega, MvPolynomial.aeval_C]
  rfl

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
lemma evalRowsLtOmega_X_last (m : ℕ) (k : Fin 4) :
    evalRowsLtOmega R₀ m (MvPolynomial.X (Fin.last m, k)) = MvPolynomial.X k := by
  rw [evalRowsLtOmega, MvPolynomial.aeval_X]; simp

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
lemma evalRowsLtOmega_X_castSucc (m : ℕ) (j : Fin m) (k : Fin 4) :
    evalRowsLtOmega R₀ m (MvPolynomial.X (j.castSucc, k)) =
      MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j, k))) := by
  rw [evalRowsLtOmega, MvPolynomial.aeval_X]; simp

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- `evalRowsLtOmega` is injective on `R₀[u^{(0)}, ..., u^{(m)}]`. -/
lemma evalRowsLtOmega_injective (m : ℕ) :
    Function.Injective (evalRowsLtOmega R₀ m) := by
  classical
  let splitLast : MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀] MvPolynomial (Fin 4) (R1 R₀ m) :=
    MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
      Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (MvPolynomial.X (j, p.2))) p.1
  have hsplit_C : ∀ c : R₀, splitLast (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [splitLast]
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m)]
    rfl
  have hsplit_last : ∀ k : Fin 4, splitLast (MvPolynomial.X (Fin.last m, k)) = MvPolynomial.X k := fun k => by
    dsimp only [splitLast]; rw [MvPolynomial.aeval_X]; simp
  have hsplit_cast : ∀ (j : Fin m) (k : Fin 4),
      splitLast (MvPolynomial.X (j.castSucc, k)) = MvPolynomial.C (MvPolynomial.X (j, k)) := fun j k => by
    dsimp only [splitLast]; rw [MvPolynomial.aeval_X]; simp
  have hsplit_inj : Function.Injective splitLast := by
    let unsplit : MvPolynomial (Fin 4) (R1 R₀ m) →+* MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
      MvPolynomial.eval₂Hom
        (MvPolynomial.eval₂Hom MvPolynomial.C fun p : Fin m × Fin 4 =>
          MvPolynomial.X (p.1.castSucc, p.2))
        (fun k : Fin 4 => MvPolynomial.X (Fin.last m, k))
    refine Function.LeftInverse.injective (g := unsplit) fun g => ?_
    have hcomp : unsplit.comp splitLast.toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply, hsplit_C]
        simp [unsplit]
      · intro p
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
        rcases p with ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [hsplit_last]; simp [unsplit]
        · rw [hsplit_cast]; simp [unsplit]
    exact RingHom.congr_fun hcomp g
  have hfact : ∀ g, evalRowsLtOmega R₀ m g =
      (splitLast g).map (algebraMap (R1 R₀ m) (Omega R₀ m)) := by
    intro g
    have hcomp : (evalRowsLtOmega R₀ m).toRingHom =
        (MvPolynomial.map (algebraMap (R1 R₀ m) (Omega R₀ m))).comp splitLast.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C, hsplit_C,
          MvPolynomial.map_C, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
        rfl
      · intro p
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rcases p with ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [evalRowsLtOmega_X_last, hsplit_last, MvPolynomial.map_X]
        · rw [evalRowsLtOmega_X_castSucc, hsplit_cast, MvPolynomial.map_C]
    exact RingHom.congr_fun hcomp g
  have hR1_inj : Function.Injective (algebraMap (R1 R₀ m) (Omega R₀ m)) := by
    rw [IsScalarTower.algebraMap_eq (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
    exact (algebraMap (E1 R₀ m) (Omega R₀ m)).injective.comp
      (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m))
  intro g₁ g₂ h
  rw [hfact, hfact] at h
  exact hsplit_inj (MvPolynomial.map_injective _ hR1_inj h)

/-- Convert `MvPolynomial (Fin 4) K` to a univariate polynomial in `X 0` over `MvPolynomial (Fin 3) K`. -/
noncomputable def toPolyX0 (K : Type u) [CommRing K] :
    MvPolynomial (Fin 4) K →ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X (fun i : Fin 3 => Polynomial.C (MvPolynomial.X i)))

lemma toPolyX0_C (K : Type u) [CommRing K] (a : K) :
    toPolyX0 K (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  rw [toPolyX0, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K)]
  rfl

lemma toPolyX0_X0 (K : Type u) [CommRing K] :
    toPolyX0 K (MvPolynomial.X 0) = Polynomial.X := by
  rw [toPolyX0, MvPolynomial.aeval_X]; simp

lemma toPolyX0_X_succ (K : Type u) [CommRing K] (i : Fin 3) :
    toPolyX0 K (MvPolynomial.X i.succ) = Polynomial.C (MvPolynomial.X i) := by
  rw [toPolyX0, MvPolynomial.aeval_X]; simp

lemma toPolyX0_injective (K : Type u) [CommRing K] : Function.Injective (toPolyX0 K) := by
  let back : Polynomial (MvPolynomial (Fin 3) K) →+* MvPolynomial (Fin 4) K :=
    Polynomial.eval₂RingHom
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 => MvPolynomial.X i.succ))
      (MvPolynomial.X 0)
  refine Function.LeftInverse.injective (g := back) fun g => ?_
  have hcomp : back.comp (toPolyX0 K).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
        toPolyX0_C]
      simp [back]
    · intro k
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [toPolyX0_X0]; simp [back]
      · rw [toPolyX0_X_succ]; simp [back]
  exact RingHom.congr_fun hcomp g

/-- Product of linear forms `∏_σ (∑_k X_k * β_σ(k))` in `MvPolynomial (Fin 4) (Omega R₀ m)`. -/
noncomputable def splitProd {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    MvPolynomial (Fin 4) (Omega R₀ m) :=
  haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  haveI : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
    ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k)

private noncomputable def splitSuL (L : Type u) [CommRing L] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 3) L →ₐ[L] MvPolynomial (Fin 3) (MvPolynomial (Fin m × Fin 3) L) :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 3 =>
    Fin.lastCases (MvPolynomial.X p.2)
      (fun j' => MvPolynomial.C (MvPolynomial.X (j', p.2))) p.1

private lemma splitSuL_C (L : Type u) [CommRing L] (m : ℕ) (a : L) :
    splitSuL L m (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
  rw [splitSuL, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin m × Fin 3) L)]
  rfl

private lemma splitSuL_X_last (L : Type u) [CommRing L] (m : ℕ) (i : Fin 3) :
    splitSuL L m (MvPolynomial.X (Fin.last m, i)) = MvPolynomial.X i := by
  rw [splitSuL, MvPolynomial.aeval_X]; simp

private lemma splitSuL_X_castSucc (L : Type u) [CommRing L] (m : ℕ) (j : Fin m) (i : Fin 3) :
    splitSuL L m (MvPolynomial.X (j.castSucc, i)) = MvPolynomial.C (MvPolynomial.X (j, i)) := by
  rw [splitSuL, MvPolynomial.aeval_X]; simp

private lemma splitSuL_inclRowsLtAff (L : Type u) [CommRing L] (m : ℕ)
    (q : MvPolynomial (Fin m × Fin 3) L) :
    splitSuL L m (inclRowsLtAff L m q) = MvPolynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    have h1 : inclRowsLtAff L m (MvPolynomial.C x) = MvPolynomial.C x := by
      rw [inclRowsLtAff, MvPolynomial.aeval_C]; rfl
    rw [h1, splitSuL_C]
  | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X q p ih =>
    rw [map_mul, map_mul, map_mul, ih]
    refine congr_arg (MvPolynomial.C q * ·) ?_
    have hX : inclRowsLtAff L m (MvPolynomial.X p) = MvPolynomial.X (p.1.castSucc, p.2) := by
      rw [inclRowsLtAff, MvPolynomial.aeval_X]
    rw [hX, splitSuL_X_castSucc]

private noncomputable def polyR1ToRu (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    Polynomial (MvPolynomial (Fin 3) (R1 R₀ m)) →+* MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (inclRowsLt R₀ m).toRingHom fun i : Fin 3 => MvPolynomial.X (Fin.last m, i.succ))
    (MvPolynomial.X (Fin.last m, 0))

private lemma phiChow_polyR1ToRu_eq_zero
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    (pR₁ : Polynomial (MvPolynomial (Fin 3) (R1 R₀ m)))
    (heval :
      haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
      letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
      Polynomial.eval₂
        ((MvPolynomial.map (algebraMap (E1 R₀ m) (L1 𝔭 m))).comp
          (MvPolynomial.map (algebraMap (R1 R₀ m) (E1 R₀ m))))
        (-∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)))
        pR₁ = 0) :
    phiChow 𝔭 m (polyR1ToRu R₀ m pR₁) = 0 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  let SuToL1 : MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) →+* MvPolynomial (Fin 3) (L1 𝔭 m) :=
    (MvPolynomial.map (algebraMap (S1 𝔭 m) (L1 𝔭 m))).comp (splitSuL (FuncField 𝔭) m).toRingHom
  have hSuToL1_inj : Function.Injective SuToL1 := by
    have hsplit_inj : Function.Injective (splitSuL (FuncField 𝔭) m) := by
      let unsplit : MvPolynomial (Fin 3) (S1 𝔭 m) →+* MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) :=
        MvPolynomial.eval₂Hom (inclRowsLtAff (FuncField 𝔭) m).toRingHom
          (fun i : Fin 3 => MvPolynomial.X (Fin.last m, i))
      refine Function.LeftInverse.injective (g := unsplit) fun q => ?_
      have hcomp : unsplit.comp (splitSuL (FuncField 𝔭) m).toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro x
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
            splitSuL_C]
          simp [unsplit, inclRowsLtAff]
        · intro p
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
          rcases p with ⟨j, i⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [splitSuL_X_last]; simp [unsplit]
          · rw [splitSuL_X_castSucc]; simp [unsplit, inclRowsLtAff]
      exact RingHom.congr_fun hcomp q
    exact (MvPolynomial.map_injective _ (IsFractionRing.injective (S1 𝔭 m) (L1 𝔭 m))).comp hsplit_inj
  apply hSuToL1_inj
  rw [map_zero]
  have hcomp_inner :
      (SuToL1.comp (phiChow 𝔭 m).toRingHom).comp
        (MvPolynomial.eval₂Hom (inclRowsLt R₀ m).toRingHom
          (fun i : Fin 3 => MvPolynomial.X (Fin.last m, i.succ))) =
      (MvPolynomial.map (algebraMap (E1 R₀ m) (L1 𝔭 m))).comp
        (MvPolynomial.map (algebraMap (R1 R₀ m) (E1 R₀ m))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, MvPolynomial.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        phiChow_inclRowsLt, splitSuL_inclRowsLtAff, MvPolynomial.map_C]
      exact congr_arg MvPolynomial.C (embE1_algebraMap h𝔭 hdim r).symm
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, MvPolynomial.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hX : phiChow 𝔭 m (MvPolynomial.X (Fin.last m, i.succ)) = MvPolynomial.X (Fin.last m, i) := by
        rw [phiChow, MvPolynomial.aeval_X]; rfl
      rw [hX, splitSuL_X_last, MvPolynomial.map_X]
  have hX0_img : SuToL1 (phiChow 𝔭 m (MvPolynomial.X (Fin.last m, 0))) =
      -∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)) := by
    have hX : phiChow 𝔭 m (MvPolynomial.X (Fin.last m, 0)) =
        linForm (FuncField 𝔭) (xiAff 𝔭) (m + 1) (Fin.last m) := by
      rw [phiChow, MvPolynomial.aeval_X]; rfl
    rw [hX, linForm, map_neg, map_sum]
    refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    dsimp only [SuToL1]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_mul,
      splitSuL_X_last, splitSuL_C, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have h1 := Polynomial.hom_eval₂ pR₁
    (MvPolynomial.eval₂Hom (inclRowsLt R₀ m).toRingHom fun i : Fin 3 => MvPolynomial.X (Fin.last m, i.succ))
    (SuToL1.comp (phiChow 𝔭 m).toRingHom) (MvPolynomial.X (Fin.last m, 0))
  rw [hcomp_inner] at h1
  have h2 : (SuToL1.comp (phiChow 𝔭 m).toRingHom) (MvPolynomial.X (Fin.last m, 0)) =
      -∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)) :=
    hX0_img
  rw [h2] at h1
  rw [polyR1ToRu, Polynomial.coe_eval₂RingHom]
  exact h1.trans heval

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Cayley-Hamilton annihilator: there exists `G ∈ ker (phiChow 𝔭 m)` and nonzero `a ∈ R₁`
such that `toPolyX0 (evalRowsLtOmega G)` has degree `d = [L₁ : E₁]` with leading coefficient
`MvPolynomial.C (algebraMap R₁ Ω a)`. -/
private lemma exists_cayley_hamilton_annihilator
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    ∃ (G : MvPolynomial (Fin (m + 1) × Fin 4) R₀) (a : R1 R₀ m),
      a ≠ 0 ∧ phiChow 𝔭 m G = 0 ∧
      (toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G)).natDegree =
        Module.finrank (E1 R₀ m) (L1 𝔭 m) ∧
      (toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G)).leadingCoeff =
        MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) a) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  set d := Module.finrank (E1 R₀ m) (L1 𝔭 m)
  have hd_pos : 0 < d := Module.finrank_pos
  let b : Module.Basis (Fin d) (E1 R₀ m) (L1 𝔭 m) := Module.finBasis (E1 R₀ m) (L1 𝔭 m)
  let A : Fin 3 → Fin d → Fin d → E1 R₀ m := fun i r s =>
    b.repr (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i) * b r) s
  have hA_mul : ∀ (i : Fin 3) (r : Fin d),
      ∑ s : Fin d, algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s) * b s =
        algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i) * b r := by
    intro i r
    have hsum := b.sum_repr (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i) * b r)
    simpa [A, Algebra.smul_def] using hsum
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 3) (E1 R₀ m)) :=
    -∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) (E1 R₀ m)) • (Matrix.of (A i)).map MvPolynomial.C
  set pM : Polynomial (MvPolynomial (Fin 3) (E1 R₀ m)) := M.charpoly
  have hpM_monic : pM.Monic := Matrix.charpoly_monic M
  have hpM_deg : pM.natDegree = d := by
    simp [pM]
  -- Map `M` entrywise to `MvPolynomial (Fin 3) (L1 𝔭 m)` and check eigenvector identity for `b`
  let embPoly : MvPolynomial (Fin 3) (E1 R₀ m) →+* MvPolynomial (Fin 3) (L1 𝔭 m) :=
    MvPolynomial.map (algebraMap (E1 R₀ m) (L1 𝔭 m))
  let M_L1 : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 3) (L1 𝔭 m)) := M.map embPoly
  let wL1 : MvPolynomial (Fin 3) (L1 𝔭 m) :=
    -∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i))
  have hM_mul : ∀ r : Fin d,
      ∑ s : Fin d, M_L1 r s * MvPolynomial.C (b s) = wL1 * MvPolynomial.C (b r) := by
    intro r
    have hEntry : ∀ s : Fin d, M_L1 r s =
        -∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) := by
      intro s
      change embPoly (M r s) = _
      have hMrs : M r s = -∑ i : Fin 3,
          (MvPolynomial.X i : MvPolynomial (Fin 3) (E1 R₀ m)) * MvPolynomial.C (A i r s) := by
        simp only [M, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply, Matrix.of_apply]
      rw [hMrs, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [embPoly]
      rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    calc ∑ s : Fin d, M_L1 r s * MvPolynomial.C (b s)
        = ∑ s : Fin d, -(∑ i : Fin 3, MvPolynomial.X i *
            MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) * MvPolynomial.C (b s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hEntry s]
          set S : MvPolynomial (Fin 3) (L1 𝔭 m) := ∑ i : Fin 3, MvPolynomial.X i *
            MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s))
          calc (-S) * MvPolynomial.C (b s) = -(S * MvPolynomial.C (b s)) := by ring
            _ = -(∑ i : Fin 3, MvPolynomial.X i *
                MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) * MvPolynomial.C (b s)) := by
              rw [Finset.sum_mul]
      _ = -(∑ s : Fin d, ∑ i : Fin 3, MvPolynomial.X i *
            MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) * MvPolynomial.C (b s)) := by
          rw [Finset.sum_neg_distrib]
      _ = -(∑ i : Fin 3, ∑ s : Fin d, MvPolynomial.X i *
            MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) * MvPolynomial.C (b s)) := by
          rw [Finset.sum_comm]
      _ = wL1 * MvPolynomial.C (b r) := by
          have hw : wL1 * MvPolynomial.C (b r) = -(∑ i : Fin 3,
              MvPolynomial.X i * MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)) *
                MvPolynomial.C (b r)) := by
            set W : MvPolynomial (Fin 3) (L1 𝔭 m) := ∑ i : Fin 3, MvPolynomial.X i *
              MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i))
            change (-W) * MvPolynomial.C (b r) = _
            calc (-W) * MvPolynomial.C (b r) = -(W * MvPolynomial.C (b r)) := by ring
              _ = -(∑ i : Fin 3, MvPolynomial.X i *
                  MvPolynomial.C (algebraMap (FuncField 𝔭) (L1 𝔭 m) (xiAff 𝔭 i)) * MvPolynomial.C (b r)) := by
                rw [Finset.sum_mul]
          rw [hw]
          refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
          have hmul : ∑ s : Fin d,
              MvPolynomial.X i * MvPolynomial.C (algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s)) *
                MvPolynomial.C (b s) =
              MvPolynomial.X i * MvPolynomial.C
                (∑ s : Fin d, algebraMap (E1 R₀ m) (L1 𝔭 m) (A i r s) * b s) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [map_mul, mul_assoc]
          rw [hmul, hA_mul i r, map_mul, mul_assoc]
  have hM_pow : ∀ (k : ℕ) (r : Fin d),
      ∑ s : Fin d, (M_L1 ^ k) r s * MvPolynomial.C (b s) = wL1 ^ k * MvPolynomial.C (b r) := by
    intro k
    induction k with
    | zero =>
      intro r
      simp [Matrix.one_apply]
    | succ k ih =>
      intro r
      rw [pow_succ', pow_succ']
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ t : Fin d, ∑ s : Fin d, M_L1 r t * (M_L1 ^ k) t s * MvPolynomial.C (b s)
          = ∑ t : Fin d, M_L1 r t * (∑ s : Fin d, (M_L1 ^ k) t s * MvPolynomial.C (b s)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ t : Fin d, M_L1 r t * (wL1 ^ k * MvPolynomial.C (b t)) := by
            refine Finset.sum_congr rfl fun t _ => by rw [ih t]
        _ = wL1 ^ k * (∑ t : Fin d, M_L1 r t * MvPolynomial.C (b t)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = wL1 * wL1 ^ k * MvPolynomial.C (b r) := by
            rw [hM_mul r]; ring
  -- Evaluate `pM` at `wL1` using `Matrix.aeval_self_charpoly M`
  have hpM_zero_wL1 : Polynomial.eval₂ embPoly wL1 pM = 0 := by
    have haeval0 : Polynomial.aeval M pM = 0 := Matrix.aeval_self_charpoly M
    have hmap0 : (Polynomial.aeval M pM).map embPoly = 0 := by rw [haeval0]; simp
    -- Expand `Polynomial.eval₂` on `(0 : Fin d)`-th row
    set r0 : Fin d := ⟨0, hd_pos⟩
    have hrow_zero : ∑ s : Fin d, ((Polynomial.aeval M pM).map embPoly) r0 s * MvPolynomial.C (b s) = 0 := by
      rw [hmap0]; simp
    have hrow_eval : ∑ s : Fin d, ((Polynomial.aeval M pM).map embPoly) r0 s * MvPolynomial.C (b s) =
        Polynomial.eval₂ embPoly wL1 pM * MvPolynomial.C (b r0) := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
      have hpow : ∀ n : ℕ, (M ^ n).map embPoly = M_L1 ^ n := by
        intro n
        induction n with
        | zero => refine Matrix.ext fun u v => ?_; simp [Matrix.one_apply, apply_ite]
        | succ n ihn =>
          rw [pow_succ, pow_succ, ← ihn]
          refine Matrix.ext fun u v => ?_
          simp [Matrix.mul_apply, map_sum, map_mul, M_L1]
      have hmap_sum : (∑ k ∈ Finset.range (pM.natDegree + 1), pM.coeff k • M ^ k).map embPoly =
          ∑ k ∈ Finset.range (pM.natDegree + 1), embPoly (pM.coeff k) • M_L1 ^ k := by
        refine Matrix.ext fun r s => ?_
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact congr_arg (embPoly (pM.coeff k) * ·) (congr_fun (congr_fun (hpow k) r) s)
      rw [hmap_sum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ s : Fin d, embPoly (pM.coeff k) * (M_L1 ^ k) r0 s * MvPolynomial.C (b s)
          = embPoly (pM.coeff k) * (∑ s : Fin d, (M_L1 ^ k) r0 s * MvPolynomial.C (b s)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        _ = embPoly (pM.coeff k) * wL1 ^ k * MvPolynomial.C (b r0) := by
            rw [hM_pow k r0]; ring
    rw [hrow_eval] at hrow_zero
    have hb0 : MvPolynomial.C (b r0) ≠ (0 : MvPolynomial (Fin 3) (L1 𝔭 m)) := fun h =>
      b.ne_zero r0 (MvPolynomial.C_eq_zero.mp h)
    exact (mul_eq_zero.mp hrow_zero).resolve_right hb0
  -- Clear denominators from `R₁` in all coefficients of `pM : Polynomial (MvPolynomial (Fin 3) (E1 R₀ m))`!
  -- Each coeff `pM.coeff k` is a finite sum of monomials `α : Fin 3 →₀ ℕ` with coefficients in `E1 R₀ m`.
  -- Collect all pairs `(k, α)` into a single `Finset` and take the product of their `R1`-denominators!
  let pairs : Finset (ℕ × (Fin 3 →₀ ℕ)) :=
    pM.support.biUnion fun k => (pM.coeff k).support.map
      ⟨fun α => (k, α), fun _ _ h => congr_arg Prod.snd h⟩
  have hden_exists : ∀ q : ℕ × (Fin 3 →₀ ℕ),
      ∃ (num : R1 R₀ m) (den : nonZeroDivisors (R1 R₀ m)),
        algebraMap (R1 R₀ m) (E1 R₀ m) num =
          algebraMap (R1 R₀ m) (E1 R₀ m) den * (pM.coeff q.1).coeff q.2 := by
    intro q
    obtain ⟨⟨num, den⟩, hq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R1 R₀ m))
      ((pM.coeff q.1).coeff q.2)
    dsimp only at hq
    refine ⟨num, den, ?_⟩
    rw [← hq, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
    intro h0
    exact nonZeroDivisors.ne_zero den.2 (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h0, map_zero]))
  let denOf : ℕ × (Fin 3 →₀ ℕ) → nonZeroDivisors (R1 R₀ m) := fun q =>
    Classical.choose (Classical.choose_spec (hden_exists q))
  let a : R1 R₀ m := ∏ q ∈ pairs, (denOf q : R1 R₀ m)
  have ha0 : a ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q _ => nonZeroDivisors.ne_zero (denOf q).2
  -- For EVERY `k : ℕ` and `α : Fin 3 →₀ ℕ`, `algebraMap R1 E1 a * (pM.coeff k).coeff α` lifts to `R1 R₀ m`!
  have hlift_coeff : ∀ (k : ℕ) (α : Fin 3 →₀ ℕ),
      ∃ c : R1 R₀ m, algebraMap (R1 R₀ m) (E1 R₀ m) c =
        algebraMap (R1 R₀ m) (E1 R₀ m) a * (pM.coeff k).coeff α := by
    intro k α
    by_cases hmem : (k, α) ∈ pairs
    · set num := Classical.choose (hden_exists (k, α))
      have hspec : algebraMap (R1 R₀ m) (E1 R₀ m) num =
          algebraMap (R1 R₀ m) (E1 R₀ m) (denOf (k, α) : R1 R₀ m) * (pM.coeff k).coeff α :=
        Classical.choose_spec (Classical.choose_spec (hden_exists (k, α)))
      refine ⟨(∏ q ∈ pairs.erase (k, α), (denOf q : R1 R₀ m)) * num, ?_⟩
      dsimp only [a]
      rw [map_mul, hspec, ← mul_assoc, ← map_mul, mul_comm _ (denOf (k, α) : R1 R₀ m),
        Finset.mul_prod_erase pairs (fun q => (denOf q : R1 R₀ m)) hmem]
    · have h0 : (pM.coeff k).coeff α = 0 := by
        by_contra hne
        have hk : k ∈ pM.support := Polynomial.mem_support_iff.mpr fun hk0 =>
          hne (by rw [hk0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
        have hα : α ∈ (pM.coeff k).support := Finsupp.mem_support_iff.mpr hne
        exact hmem (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_map.mpr ⟨α, hα, rfl⟩⟩)
      exact ⟨0, by rw [h0, mul_zero, map_zero]⟩
  -- Assemble `pR₁ : Polynomial (MvPolynomial (Fin 3) (R1 R₀ m))` such that
  -- `pR₁.map (MvPolynomial.map (algebraMap R1 E1)) = C (C (algebraMap R1 E1 a)) * pM`
  let coeffR₁ : ℕ → MvPolynomial (Fin 3) (R1 R₀ m) := fun k =>
    ∑ α ∈ (pM.coeff k).support, MvPolynomial.monomial α (Classical.choose (hlift_coeff k α))
  let pR₁ : Polynomial (MvPolynomial (Fin 3) (R1 R₀ m)) :=
    ∑ k ∈ pM.support, Polynomial.monomial k (coeffR₁ k)
  have hpR₁_coeff : ∀ k, pR₁.coeff k = coeffR₁ k := by
    intro k
    change (Polynomial.lcoeff _ k) pR₁ = _
    simp only [pR₁, map_sum, Polynomial.lcoeff_apply]
    by_cases hk : k ∈ pM.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero]
      · simp [coeffR₁, Polynomial.notMem_support_iff.mp hk]
      · intro j hj; exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hj)
  have hcoeffR₁_map : ∀ k,
      (coeffR₁ k).map (algebraMap (R1 R₀ m) (E1 R₀ m)) =
        MvPolynomial.C (algebraMap (R1 R₀ m) (E1 R₀ m) a) * pM.coeff k := by
    intro k
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    change algebraMap (R1 R₀ m) (E1 R₀ m) ((MvPolynomial.lcoeff (R1 R₀ m) α) (coeffR₁ k)) = _
    simp only [coeffR₁, map_sum, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ (pM.coeff k).support
    · rw [Finset.sum_eq_single α]
      · simp only [↓reduceIte]
        exact Classical.choose_spec (hlift_coeff k α)
      · intro β _ hne; rw [ite_eq_right_iff.mpr fun h => (hne h).elim, map_zero]
      · intro hnot; exact (hnot hα).elim
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp hα, mul_zero]
      · intro β hβ
        have hne : β ≠ α := fun h => hα (h ▸ hβ)
        rw [ite_eq_right_iff.mpr fun h => (hne h).elim, map_zero]
  have hpR₁_map : pR₁.map (MvPolynomial.map (algebraMap (R1 R₀ m) (E1 R₀ m))) =
      Polynomial.C (MvPolynomial.C (algebraMap (R1 R₀ m) (E1 R₀ m) a)) * pM := by
    ext k
    rw [Polynomial.coeff_map, hpR₁_coeff, hcoeffR₁_map, Polynomial.coeff_C_mul]
  -- Convert `pR₁` into `G ∈ MvPolynomial (Fin (m+1) × Fin 4) R₀`!
  set G : MvPolynomial (Fin (m + 1) × Fin 4) R₀ := polyR1ToRu R₀ m pR₁
  have htoPoly_G : toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G) =
      Polynomial.C (MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) a)) *
        pM.map (MvPolynomial.map (algebraMap (E1 R₀ m) (Omega R₀ m))) := by
    have hcomp_inner :
        ((toPolyX0 (Omega R₀ m)).toRingHom.comp (evalRowsLtOmega R₀ m).toRingHom).comp
          (MvPolynomial.eval₂Hom (inclRowsLt R₀ m).toRingHom
            (fun i : Fin 3 => MvPolynomial.X (Fin.last m, i.succ))) =
        Polynomial.C.comp (MvPolynomial.map (algebraMap (R1 R₀ m) (Omega R₀ m))) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]
        have hincl : evalRowsLtOmega R₀ m (inclRowsLt R₀ m r) =
            MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) r) := by
          induction r using MvPolynomial.induction_on with
          | C c =>
            have h1 : inclRowsLt R₀ m (MvPolynomial.C c) = MvPolynomial.C c := by
              rw [inclRowsLt, MvPolynomial.aeval_C]; rfl
            rw [h1, evalRowsLtOmega_C, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
            rfl
          | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X r q ih =>
            rw [map_mul, map_mul, map_mul, map_mul, ih]
            congr 1
            have hX : inclRowsLt R₀ m (MvPolynomial.X q) = MvPolynomial.X (q.1.castSucc, q.2) := by
              rw [inclRowsLt, MvPolynomial.aeval_X]
            rw [hX, evalRowsLtOmega_X_castSucc]
        rw [hincl, toPolyX0_C]
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          evalRowsLtOmega_X_last, toPolyX0_X_succ, MvPolynomial.map_X]
    have hG_poly : toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G) =
        pR₁.map (MvPolynomial.map (algebraMap (R1 R₀ m) (Omega R₀ m))) := by
      dsimp only [G, polyR1ToRu]
      change ((toPolyX0 (Omega R₀ m)).toRingHom.comp (evalRowsLtOmega R₀ m).toRingHom)
        (Polynomial.eval₂RingHom _ _ pR₁) = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hcomp_inner,
        RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalRowsLtOmega_X_last, toPolyX0_X0, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]
    rw [hG_poly]
    have hmap_comp : MvPolynomial.map (σ := Fin 3) (algebraMap (R1 R₀ m) (Omega R₀ m)) =
        (MvPolynomial.map (σ := Fin 3) (algebraMap (E1 R₀ m) (Omega R₀ m))).comp
          (MvPolynomial.map (σ := Fin 3) (algebraMap (R1 R₀ m) (E1 R₀ m))) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
      · intro i; simp
    rw [hmap_comp, ← Polynomial.map_map, hpR₁_map, Polynomial.map_mul, Polynomial.map_C,
      MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
  refine ⟨G, a, ha0, ?_, ?_, ?_⟩
  · refine phiChow_polyR1ToRu_eq_zero h𝔭 hdim pR₁ ?_
    rw [← Polynomial.eval₂_map, hpR₁_map, Polynomial.eval₂_mul, hpM_zero_wL1, mul_zero]
  · rw [htoPoly_G]
    have haΩ : MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) a) ≠
        (0 : MvPolynomial (Fin 3) (Omega R₀ m)) := by
      intro h0
      have h1 : algebraMap (R1 R₀ m) (Omega R₀ m) a = 0 := MvPolynomial.C_eq_zero.mp h0
      rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at h1
      have h2 : algebraMap (R1 R₀ m) (E1 R₀ m) a = 0 :=
        (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (by rw [h1, map_zero])
      exact ha0 (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h2, map_zero]))
    rw [Polynomial.natDegree_C_mul haΩ, hpM_monic.natDegree_map _, hpM_deg]
  · rw [htoPoly_G]
    have hmon : (pM.map (MvPolynomial.map (algebraMap (E1 R₀ m) (Omega R₀ m)))).Monic :=
      hpM_monic.map _
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

/-- The linear form root `-∑ i, u_{m, i+1} * β_σ(i+1)` of `toPolyX0 (evalRowsLtOmega F)`. -/
private noncomputable def wRoot {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) :
    MvPolynomial (Fin 3) (Omega R₀ m) :=
  -∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (betaPoint h𝔭 hdim σ i.succ)

private lemma wRoot_injective {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    Function.Injective (wRoot h𝔭 hdim) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  intro σ₁ σ₂ h
  have hsum : ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (betaPoint h𝔭 hdim σ₁ i.succ) =
      ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (betaPoint h𝔭 hdim σ₂ i.succ) :=
    neg_injective h
  refine betaPoint_injective h𝔭 hdim (funext fun j => ?_)
  have hcoeff := congr_arg (MvPolynomial.lcoeff (Omega R₀ m) (Finsupp.single j 1)) hsum
  have eval_lcoeff : ∀ σ : L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m,
      (MvPolynomial.lcoeff (Omega R₀ m) (Finsupp.single j 1))
        (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.C (betaPoint h𝔭 hdim σ i.succ)) =
      betaPoint h𝔭 hdim σ j.succ := by
    intro σ
    rw [map_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.lcoeff_apply, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp
    · intro i _ hne
      rw [MvPolynomial.lcoeff_apply, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne' : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun heq =>
        hne (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) heq)
      rw [ite_eq_right_iff.mpr fun h0 => (hne' h0).elim, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  rw [eval_lcoeff σ₁, eval_lcoeff σ₂] at hcoeff
  exact hcoeff

private lemma toPolyX0_evalRowsLtOmega_eval_root
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m)
    {G : MvPolynomial (Fin (m + 1) × Fin 4) R₀} (hG : phiChow 𝔭 m G = 0) :
    (toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G)).eval (wRoot h𝔭 hdim σ) = 0 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  let evσ : MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) →+* MvPolynomial (Fin 3) (Omega R₀ m) :=
    (MvPolynomial.map σ.toRingHom).comp
      ((MvPolynomial.map (algebraMap (S1 𝔭 m) (L1 𝔭 m))).comp (splitSuL (FuncField 𝔭) m).toRingHom)
  have hcomp :
      ((Polynomial.evalRingHom (wRoot h𝔭 hdim σ)).comp (toPolyX0 (Omega R₀ m)).toRingHom).comp
        (evalRowsLtOmega R₀ m).toRingHom =
      evσ.comp (phiChow 𝔭 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C, toPolyX0_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      have hphiC : phiChow 𝔭 m (MvPolynomial.C c) = MvPolynomial.C (algebraMap R₀ (FuncField 𝔭) c) := by
        rw [phiChow, MvPolynomial.aeval_C]; rfl
      rw [hphiC]
      dsimp only [evσ]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        splitSuL_C, MvPolynomial.map_C]
      refine congr_arg MvPolynomial.C ?_
      have hcL1 : algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.C (algebraMap R₀ (FuncField 𝔭) c)) =
          algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) := by
        change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c))
        rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C]; rfl
      rw [hcL1, σ.commutes, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m),
        IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
      rfl
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases p with ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) k
        · rw [evalRowsLtOmega_X_last, toPolyX0_X0, Polynomial.coe_evalRingHom, Polynomial.eval_X]
          have hX : phiChow 𝔭 m (MvPolynomial.X (Fin.last m, 0)) =
              linForm (FuncField 𝔭) (xiAff 𝔭) (m + 1) (Fin.last m) := by
            rw [phiChow, MvPolynomial.aeval_X]; rfl
          rw [hX, linForm, map_neg, map_sum]
          dsimp only [wRoot]
          refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
          dsimp only [evσ]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_mul, splitSuL_X_last, splitSuL_C, MvPolynomial.map_X, MvPolynomial.map_C]
          rfl
        · rw [evalRowsLtOmega_X_last, toPolyX0_X_succ, Polynomial.coe_evalRingHom, Polynomial.eval_C]
          have hX : phiChow 𝔭 m (MvPolynomial.X (Fin.last m, i.succ)) = MvPolynomial.X (Fin.last m, i) := by
            rw [phiChow, MvPolynomial.aeval_X]; rfl
          rw [hX]
          dsimp only [evσ]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            splitSuL_X_last, MvPolynomial.map_X]
      · rw [evalRowsLtOmega_X_castSucc, toPolyX0_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have hX : (MvPolynomial.X (j'.castSucc, k) : MvPolynomial (Fin (m + 1) × Fin 4) R₀) =
            inclRowsLt R₀ m (MvPolynomial.X (j', k)) := by
          rw [inclRowsLt, MvPolynomial.aeval_X]
        rw [hX, phiChow_inclRowsLt]
        dsimp only [evσ]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          splitSuL_inclRowsLtAff, MvPolynomial.map_C]
        refine congr_arg MvPolynomial.C ?_
        have hEmb : algebraMap (S1 𝔭 m) (L1 𝔭 m) (phiRowsLt 𝔭 m (MvPolynomial.X (j', k))) =
            algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X (j', k))) :=
          (embE1_algebraMap h𝔭 hdim (MvPolynomial.X (j', k))).symm
        rw [hEmb, σ.commutes, ← IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
  have hG_ev := RingHom.congr_fun hcomp G
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.coe_evalRingHom, hG, map_zero] at hG_ev
  exact hG_ev

private lemma toPolyX0_splitProd {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    haveI : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
    toPolyX0 (Omega R₀ m) (splitProd h𝔭 hdim) =
      ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), (Polynomial.X - Polynomial.C (wRoot h𝔭 hdim σ)) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  rw [splitProd, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Fin.sum_univ_succ, map_add, map_mul, toPolyX0_X0, show betaPoint h𝔭 hdim σ 0 = 1 from rfl,
    map_one, map_one, mul_one, map_sum, wRoot, map_neg, sub_neg_eq_add, map_sum]
  refine congr_arg (Polynomial.X + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, toPolyX0_X_succ, toPolyX0_C, Polynomial.C_mul]

/-- Fundamental splitting theorem: after mapping rows `< m` into `Ω = AlgebraicClosure E₁`,
`chowForm h𝔭 hdim` splits completely into `d = [L₁ : E₁]` distinct linear factors `∑_k u_{m,k} β_σ(k)`
with leading coefficient `algebraMap R₁ Ω (chowLead h𝔭 hdim)`. -/
theorem chowForm_splits {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    evalRowsLtOmega R₀ m (chowForm h𝔭 hdim) =
      MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) *
        splitProd h𝔭 hdim := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  set F := chowForm h𝔭 hdim
  set AΩ := MvPolynomial (Fin 3) (Omega R₀ m)
  set KΩ := FractionRing AΩ
  set d := Module.finrank (E1 R₀ m) (L1 𝔭 m)
  set F_poly : Polynomial AΩ := toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m F)
  set P_poly : Polynomial AΩ := toPolyX0 (Omega R₀ m) (splitProd h𝔭 hdim)
  obtain ⟨G, a, ha0, hG0, hGdeg, hGlead⟩ := exists_cayley_hamilton_annihilator h𝔭 hdim
  set G_poly : Polynomial AΩ := toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m G)
  have hF_dvd_G : F ∣ G := (phiChow_eq_zero_iff_dvd h𝔭 hdim G).mp hG0
  have hFp_dvd_Gp : F_poly ∣ G_poly := by
    obtain ⟨Q, hQ⟩ := hF_dvd_G
    exact ⟨toPolyX0 (Omega R₀ m) (evalRowsLtOmega R₀ m Q), by
      dsimp only [F_poly, G_poly]; rw [hQ, map_mul, map_mul]⟩
  have hFp_ne : F_poly ≠ 0 := fun h0 => chowForm_ne_zero h𝔭 hdim
    (evalRowsLtOmega_injective m (toPolyX0_injective (Omega R₀ m) (by simpa [F_poly] using h0)))
  have haΩ_ne : algebraMap (R1 R₀ m) (Omega R₀ m) a ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at h0
    have h1 : algebraMap (R1 R₀ m) (E1 R₀ m) a = 0 :=
      (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (by rw [h0, map_zero])
    exact ha0 (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h1, map_zero]))
  have hGp_ne : G_poly ≠ 0 := by
    intro h0
    have hlc : G_poly.leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    rw [hGlead] at hlc
    exact haΩ_ne (MvPolynomial.C_eq_zero.mp hlc)
  have hFdeg_le : F_poly.natDegree ≤ d := by
    dsimp only [d]
    rw [← hGdeg]
    exact Polynomial.natDegree_le_of_dvd hFp_dvd_Gp hGp_ne
  -- Show `P_poly` is monic of degree `d`
  have hP_eq : P_poly = ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
      (Polynomial.X - Polynomial.C (wRoot h𝔭 hdim σ)) := toPolyX0_splitProd h𝔭 hdim
  have hP_monic : P_poly.Monic := by
    rw [hP_eq]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hP_deg : P_poly.natDegree = d := by
    rw [hP_eq, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact AlgHom.card (E1 R₀ m) (L1 𝔭 m) (Omega R₀ m)
  -- Over `KΩ = FractionRing AΩ`, the distinct roots `ι (wRoot σ)` give `P_poly.map ι ∣ F_poly.map ι`
  let ι : AΩ →+* KΩ := algebraMap AΩ KΩ
  have hι_inj : Function.Injective ι := IsFractionRing.injective AΩ KΩ
  have hPmap_dvd : P_poly.map ι ∣ F_poly.map ι := by
    rw [hP_eq, Polynomial.map_prod]
    refine Finset.prod_dvd_of_coprime ?_ fun σ _ => ?_
    · intro σ₁ _ σ₂ _ hne
      dsimp only [Function.onFun]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq => hne ?_)
      exact wRoot_injective h𝔭 hdim (hι_inj heq)
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot.def, Polynomial.eval_map]
      have hhom := Polynomial.hom_eval₂ F_poly (RingHom.id AΩ) ι (wRoot h𝔭 hdim σ)
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at hhom
      rw [← hhom, toPolyX0_evalRowsLtOmega_eval_root h𝔭 hdim σ
        ((phiChow_eq_zero_iff_dvd h𝔭 hdim F).mpr (dvd_refl F)), map_zero]
  -- Compare degrees in `Polynomial KΩ` to conclude `F_poly = C F_poly.leadingCoeff * P_poly`
  obtain ⟨QK, hQK⟩ := hPmap_dvd
  have hFmap_ne : F_poly.map ι ≠ 0 := fun h0 =>
    hFp_ne (Polynomial.map_injective ι hι_inj (by simpa using h0))
  have hPmap_monic : (P_poly.map ι).Monic := hP_monic.map ι
  have hPmap_ne : P_poly.map ι ≠ 0 := hPmap_monic.ne_zero
  have hQK_ne : QK ≠ 0 := fun h0 => hFmap_ne (by rw [hQK, h0, mul_zero])
  have hQK_deg0 : QK.natDegree = 0 := by
    have hdeg_eq : (F_poly.map ι).natDegree = (P_poly.map ι).natDegree + QK.natDegree := by
      rw [hQK, Polynomial.natDegree_mul hPmap_ne hQK_ne]
    have hFmap_deg : (F_poly.map ι).natDegree = F_poly.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hι_inj F_poly
    have hPmap_deg : (P_poly.map ι).natDegree = d := by
      rw [hP_monic.natDegree_map ι, hP_deg]
    omega
  have hQK_C : QK = Polynomial.C (ι F_poly.leadingCoeff) := by
    have h1 := Polynomial.eq_C_of_natDegree_eq_zero hQK_deg0
    have hlc := congr_arg Polynomial.leadingCoeff hQK
    rw [Polynomial.leadingCoeff_mul, hPmap_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_map_of_injective hι_inj] at hlc
    rw [h1, Polynomial.leadingCoeff_C] at hlc
    rw [h1, ← hlc]
  have hFp_eq : F_poly = Polynomial.C F_poly.leadingCoeff * P_poly := by
    apply Polynomial.map_injective ι hι_inj
    rw [hQK, hQK_C, Polynomial.map_mul, Polynomial.map_C, mul_comm]
  -- Now `F_poly ∣ G_poly` implies `F_poly.leadingCoeff` divides the unit `C (algebraMap R₁ Ω a)` in `AΩ`!
  obtain ⟨H_poly, hHG⟩ := hFp_dvd_Gp
  have hlc_mul : F_poly.leadingCoeff * H_poly.leadingCoeff =
      MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) a) := by
    rw [← Polynomial.leadingCoeff_mul, ← hHG, hGlead]
  have hunit_a : IsUnit (MvPolynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) a) : AΩ) :=
    (isUnit_iff_ne_zero.mpr haΩ_ne).map MvPolynomial.C
  have hunit_lc : IsUnit F_poly.leadingCoeff :=
    isUnit_of_dvd_unit ⟨H_poly.leadingCoeff, hlc_mul.symm⟩ hunit_a
  obtain ⟨c, _, hc_eq⟩ := mvPoly_eq_C_of_isUnit hunit_lc
  have hsplit_c : evalRowsLtOmega R₀ m F = MvPolynomial.C c * splitProd h𝔭 hdim := by
    apply toPolyX0_injective (Omega R₀ m)
    rw [map_mul, toPolyX0_C]
    simpa [F_poly, P_poly, hc_eq] using hFp_eq
  -- Evaluate both sides at `(1, 0, 0, 0)` to identify `c = algebraMap R₁ Ω (chowLead h𝔭 hdim)`!
  let e0 : Fin 4 → Omega R₀ m := Fin.cases 1 (fun _ => 0)
  have hev_lhs : MvPolynomial.eval e0 (evalRowsLtOmega R₀ m F) =
      algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) := by
    have hcomp : (MvPolynomial.eval e0).comp (evalRowsLtOmega R₀ m).toRingHom =
        (algebraMap (R1 R₀ m) (Omega R₀ m)).comp (evalLastAtE0 R₀ m).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C, MvPolynomial.eval_C,
          evalLastAtE0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
        rfl
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rcases p with ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [evalRowsLtOmega_X_last, MvPolynomial.eval_X, evalLastAtE0, MvPolynomial.aeval_X,
            Fin.lastCases_last]
          refine Fin.cases (by simp [e0]) (fun _ => by simp [e0]) k
        · rw [evalRowsLtOmega_X_castSucc, MvPolynomial.eval_C, evalLastAtE0, MvPolynomial.aeval_X,
            Fin.lastCases_castSucc]
    exact RingHom.congr_fun hcomp F
  have hev_rhs : MvPolynomial.eval e0 (MvPolynomial.C c * splitProd h𝔭 hdim) = c := by
    rw [map_mul, MvPolynomial.eval_C, splitProd, map_prod]
    have h1 : ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
        MvPolynomial.eval e0 (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k)) = 1 := by
      refine Finset.prod_eq_one fun σ _ => ?_
      rw [map_sum, Fin.sum_univ_succ]
      have h0 : MvPolynomial.eval e0 (MvPolynomial.X 0 * MvPolynomial.C (betaPoint h𝔭 hdim σ 0)) = 1 := by
        rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
        change (1 : Omega R₀ m) * 1 = 1
        ring
      have hrest : ∑ i : Fin 3,
          MvPolynomial.eval e0 (MvPolynomial.X i.succ * MvPolynomial.C (betaPoint h𝔭 hdim σ i.succ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
        change (0 : Omega R₀ m) * _ = 0
        ring
      rw [h0, hrest, add_zero]
    rw [h1, mul_one]
  have hc_val : c = algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) := by
    rw [← hev_rhs, ← hsplit_c, hev_lhs]
  rwa [hc_val] at hsplit_c

/-- The leading coefficient `chowLead h𝔭 hdim` of `u_{m, 0}^d` in `chowForm` is nonzero. -/
theorem chowLead_ne_zero {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    chowLead h𝔭 hdim ≠ 0 := by
  intro h0
  have hsplit := chowForm_splits h𝔭 hdim
  rw [h0, map_zero, map_zero, zero_mul] at hsplit
  exact chowForm_ne_zero h𝔭 hdim
    (evalRowsLtOmega_injective m (by rw [hsplit, map_zero]))

/-- The row degree `chowDeg h𝔭 hdim` equals the field extension degree `[L₁ : E₁]`. -/
theorem chowDeg_eq_finrank {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    chowDeg h𝔭 hdim = Module.finrank (E1 R₀ m) (L1 𝔭 m) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  set F := chowForm h𝔭 hdim
  set H := evalRowsLtOmega R₀ m F
  have hH_ne : H ≠ 0 := fun h0 => chowForm_ne_zero h𝔭 hdim
    (evalRowsLtOmega_injective m (by
      change evalRowsLtOmega R₀ m F = 0 at h0
      rw [h0, map_zero]))
  -- `H` is homogeneous of degree `chowDeg` (from `chowForm_isWeightedHomogeneous`)
  have hH_hom1 : H.IsHomogeneous (chowDeg h𝔭 hdim) := by
    have hFhom := chowForm_isWeightedHomogeneous h𝔭 hdim (Fin.last m)
    rw [show H = evalRowsLtOmega R₀ m F from rfl, F.as_sum, map_sum]
    refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Omega R₀ m) (chowDeg h𝔭 hdim)).sum_mem
      fun e he => ?_
    have hed : Finsupp.weight (rowWeight (Fin.last m)) e = chowDeg h𝔭 hdim :=
      hFhom (Finsupp.mem_support_iff.mp he)
    rw [MvPolynomial.monomial_eq, map_mul, evalRowsLtOmega_C, Finsupp.prod, map_prod]
    have hprod : (∏ p ∈ e.support, evalRowsLtOmega R₀ m (MvPolynomial.X p) ^ e p).IsHomogeneous
        (Finsupp.weight (rowWeight (Fin.last m)) e) := by
      have hsum : Finsupp.weight (rowWeight (Fin.last m)) e =
          ∑ p ∈ e.support, e p * rowWeight (Fin.last m) p := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [hsum]
      refine Finset.induction_on e.support (by simpa using MvPolynomial.isHomogeneous_one (Fin 4) (Omega R₀ m))
        fun p s hps ih => ?_
      rw [Finset.prod_insert hps, Finset.sum_insert hps]
      have hp : (evalRowsLtOmega R₀ m (MvPolynomial.X p) ^ e p).IsHomogeneous
          (e p * rowWeight (Fin.last m) p) := by
        rcases p with ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [evalRowsLtOmega_X_last]
          have h1 : (MvPolynomial.X k : MvPolynomial (Fin 4) (Omega R₀ m)).IsHomogeneous 1 :=
            MvPolynomial.isHomogeneous_X (Omega R₀ m) k
          simpa [rowWeight, smul_eq_mul] using h1.pow (e (Fin.last m, k))
        · rw [evalRowsLtOmega_X_castSucc, ← map_pow]
          have hne : j'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j').ne
          simpa [rowWeight, hne] using
            MvPolynomial.isHomogeneous_C (Fin 4)
              (algebraMap (R1 R₀ m) (Omega R₀ m) (MvPolynomial.X (j', k)) ^ e (j'.castSucc, k))
      exact hp.mul ih
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 4) (algebraMap R₀ (Omega R₀ m) (F.coeff e))).mul hprod
    rw [zero_add, hed] at hmul
    simp_rw [map_pow]
    exact hmul
  -- `H` is also homogeneous of degree `d = [L₁ : E₁]` (from `chowForm_splits`)
  have hH_hom2 : H.IsHomogeneous (Module.finrank (E1 R₀ m) (L1 𝔭 m)) := by
    rw [show H = evalRowsLtOmega R₀ m F from rfl, chowForm_splits h𝔭 hdim, splitProd]
    have hprod : (∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
        ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k)).IsHomogeneous
        (∑ _σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), (1 : ℕ)) := by
      refine Finset.induction_on Finset.univ
        (by simpa using MvPolynomial.isHomogeneous_one (Fin 4) (Omega R₀ m))
        fun σ s hσs ih => ?_
      rw [Finset.prod_insert hσs, Finset.sum_insert hσs]
      have hlin : (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k)).IsHomogeneous 1 := by
        refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Omega R₀ m) 1).sum_mem fun k _ => ?_
        have h1 := (MvPolynomial.isHomogeneous_X (Omega R₀ m) k).mul
          (MvPolynomial.isHomogeneous_C (Fin 4) (betaPoint h𝔭 hdim σ k))
        simpa using h1
      exact hlin.mul ih
    have hcard : ∑ _σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), (1 : ℕ) =
        Module.finrank (E1 R₀ m) (L1 𝔭 m) := by
      simp [AlgHom.card (E1 R₀ m) (L1 𝔭 m) (Omega R₀ m)]
    rw [hcard] at hprod
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 4)
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim))).mul hprod
    rwa [zero_add] at hmul
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hH_ne
  have h1 := hH_hom1 (Finsupp.mem_support_iff.mp he)
  have h2 := hH_hom2 (Finsupp.mem_support_iff.mp he)
  exact h1.symm.trans h2

/-- Every admissible prime has positive Chow degree `1 ≤ chowDeg h𝔭 hdim`. -/
theorem chowDeg_pos {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    1 ≤ chowDeg h𝔭 hdim := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  rw [chowDeg_eq_finrank h𝔭 hdim]
  exact Module.finrank_pos

/-- Key integrality theorem: for every embedding `σ : L₁ →ₐ[E₁] Ω` and coordinate `k : Fin 4`,
`algebraMap R₁ Ω (chowLead h𝔭 hdim) * β_σ(k)` is integral over `R₁ = R₀[u^{(0)}, ..., u^{(m-1)}]`. -/
theorem chowLead_mul_betaPoint_isIntegral {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m)
    (k : Fin 4) :
    IsIntegral (R1 R₀ m)
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) * betaPoint h𝔭 hdim σ k) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  refine Fin.cases ?_ (fun i => ?_) k
  · have h0 : betaPoint h𝔭 hdim σ 0 = 1 := rfl
    rw [h0, mul_one]
    exact isIntegral_algebraMap
  · -- Specialize row `m` to `u_{m, 0} ↦ T`, `u_{m, i+1} ↦ 1`, other `u_{m, r} ↦ 0`
    let specR1 : MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀] Polynomial (R1 R₀ m) :=
      MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
        Fin.lastCases
          (if p.2 = 0 then Polynomial.X else if p.2 = i.succ then 1 else 0)
          (fun j => Polynomial.C (MvPolynomial.X (j, p.2)))
          p.1
    set q : Polynomial (R1 R₀ m) := specR1 (chowForm h𝔭 hdim)
    set c : R1 R₀ m := chowLead h𝔭 hdim
    set d := Module.finrank (E1 R₀ m) (L1 𝔭 m)
    have hq_map : q.map (algebraMap (R1 R₀ m) (Omega R₀ m)) =
        Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) c) *
          ∏ τ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
            (Polynomial.X + Polynomial.C (betaPoint h𝔭 hdim τ i.succ)) := by
      let evLast : MvPolynomial (Fin 4) (Omega R₀ m) →+* Polynomial (Omega R₀ m) :=
        MvPolynomial.eval₂Hom Polynomial.C
          (fun r : Fin 4 => if r = 0 then Polynomial.X else if r = i.succ then 1 else 0)
      have hcomp : (Polynomial.mapRingHom (algebraMap (R1 R₀ m) (Omega R₀ m))).comp specR1.toRingHom =
          evLast.comp (evalRowsLtOmega R₀ m).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C,
            Polynomial.coe_mapRingHom]
          dsimp only [specR1, evLast]
          rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C,
            IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Polynomial (R1 R₀ m)),
            Polynomial.algebraMap_eq, Polynomial.map_C,
            ← IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
        · intro p
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom]
          rcases p with ⟨j, r⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [evalRowsLtOmega_X_last]
            dsimp only [specR1, evLast]
            rw [MvPolynomial.aeval_X, Fin.lastCases_last, MvPolynomial.eval₂Hom_X']
            split_ifs <;> simp
          · rw [evalRowsLtOmega_X_castSucc]
            dsimp only [specR1, evLast]
            rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc, Polynomial.map_C, MvPolynomial.eval₂Hom_C]
      have h1 := RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        chowForm_splits h𝔭 hdim, map_mul] at h1
      rw [show q.map (algebraMap (R1 R₀ m) (Omega R₀ m)) = _ from h1]
      dsimp only [evLast]
      rw [MvPolynomial.eval₂Hom_C, splitProd, map_prod]
      refine congr_arg (Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) c) * ·)
        (Finset.prod_congr rfl fun τ _ => ?_)
      rw [map_sum, Fin.sum_univ_succ]
      have h0 : MvPolynomial.eval₂Hom Polynomial.C
          (fun r : Fin 4 => if r = 0 then Polynomial.X else if r = i.succ then 1 else 0)
          (MvPolynomial.X 0 * MvPolynomial.C (betaPoint h𝔭 hdim τ 0)) = Polynomial.X := by
        rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          show betaPoint h𝔭 hdim τ 0 = 1 from rfl]
        simp
      have hrest : ∑ j : Fin 3, MvPolynomial.eval₂Hom Polynomial.C
          (fun r : Fin 4 => if r = 0 then Polynomial.X else if r = i.succ then 1 else 0)
          (MvPolynomial.X j.succ * MvPolynomial.C (betaPoint h𝔭 hdim τ j.succ)) =
          Polynomial.C (betaPoint h𝔭 hdim τ i.succ) := by
        rw [Finset.sum_eq_single i]
        · rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
          have hne0 : i.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero i
          simp [hne0]
        · intro j _ hne
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
          have hne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
          have hnei : j.succ ≠ i.succ := fun h => hne (Fin.succ_injective _ h)
          simp [hne0, hnei]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [h0, hrest]
    have hR1_inj : Function.Injective (algebraMap (R1 R₀ m) (Omega R₀ m)) := by
      rw [IsScalarTower.algebraMap_eq (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
      exact (algebraMap (E1 R₀ m) (Omega R₀ m)).injective.comp
        (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m))
    have hcΩ : algebraMap (R1 R₀ m) (Omega R₀ m) c ≠ 0 := fun h0 =>
      chowLead_ne_zero h𝔭 hdim (hR1_inj (by rw [h0, map_zero]))
    have hprod_monic : (∏ τ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
        (Polynomial.X + Polynomial.C (betaPoint h𝔭 hdim τ i.succ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_add_C _
    have hprod_deg : (∏ τ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
        (Polynomial.X + Polynomial.C (betaPoint h𝔭 hdim τ i.succ))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_add_C _]
      simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact AlgHom.card (E1 R₀ m) (L1 𝔭 m) (Omega R₀ m)
    have hq_deg : q.natDegree = d := by
      rw [← Polynomial.natDegree_map_eq_of_injective hR1_inj q, hq_map,
        Polynomial.natDegree_C_mul hcΩ, hprod_deg]
    have hq_lead : q.coeff d = c := by
      apply hR1_inj
      rw [← Polynomial.coeff_map, hq_map, Polynomial.coeff_C_mul]
      have h1 : (∏ τ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
          (Polynomial.X + Polynomial.C (betaPoint h𝔭 hdim τ i.succ))).coeff d = 1 := by
        rw [← hprod_deg]; exact hprod_monic.leadingCoeff
      rw [h1, mul_one]
    have hq_root : Polynomial.aeval (-betaPoint h𝔭 hdim σ i.succ) q = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq_map, Polynomial.eval_mul,
        Polynomial.eval_prod]
      have h0 : ∏ τ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
          (Polynomial.X + Polynomial.C (betaPoint h𝔭 hdim τ i.succ)).eval
            (-betaPoint h𝔭 hdim σ i.succ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
        simp
      rw [h0, mul_zero]
    -- Build monic polynomial `pMonic ∈ Polynomial (R1 R₀ m)` satisfied by `-(c * β_σ(i+1))`
    let pMonic : Polynomial (R1 R₀ m) :=
      Polynomial.X ^ d + ∑ r ∈ Finset.range d,
        Polynomial.C (q.coeff r * c ^ (d - 1 - r)) * Polynomial.X ^ r
    have hpMonic_monic : pMonic.Monic := by
      have hsum_deg : (∑ r ∈ Finset.range d,
          Polynomial.C (q.coeff r * c ^ (d - 1 - r)) * Polynomial.X ^ r).degree <
          (Polynomial.X ^ d : Polynomial (R1 R₀ m)).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun r hr => ?_
        have hrlt : r < d := Finset.mem_range.mp hr
        refine (Polynomial.degree_C_mul_X_pow_le r _).trans_lt ?_
        exact WithBot.coe_lt_coe.mpr hrlt
      have hmon : (Polynomial.X ^ d : Polynomial (R1 R₀ m)).Monic := Polynomial.monic_X_pow d
      exact hmon.add_of_left hsum_deg
    have hpMonic_root : Polynomial.aeval
        (-(algebraMap (R1 R₀ m) (Omega R₀ m) c * betaPoint h𝔭 hdim σ i.succ)) pMonic = 0 := by
      set cΩ := algebraMap (R1 R₀ m) (Omega R₀ m) c
      set x := -betaPoint h𝔭 hdim σ i.succ
      have harg : -(cΩ * betaPoint h𝔭 hdim σ i.succ) = cΩ * x := by ring
      rw [harg]
      have hd1 : 1 ≤ d := Module.finrank_pos
      have hcalc : Polynomial.aeval (cΩ * x) pMonic =
          cΩ ^ (d - 1) * Polynomial.aeval x q := by
        dsimp only [pMonic]
        rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
        conv_rhs => rw [q.as_sum_range_C_mul_X_pow, hq_deg, Finset.sum_range_succ, map_add,
          map_sum, map_mul, Polynomial.aeval_C, hq_lead, map_pow, Polynomial.aeval_X, mul_add]
        rw [add_comm]
        refine congr_arg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrlt : r < d := Finset.mem_range.mp hr
          rw [map_mul, Polynomial.aeval_C, map_mul, map_pow, map_pow, Polynomial.aeval_X,
            map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow]
          have hexp : d - 1 - r + r = d - 1 := Nat.sub_add_cancel (by omega)
          calc algebraMap (R1 R₀ m) (Omega R₀ m) (q.coeff r) * cΩ ^ (d - 1 - r) * (cΩ ^ r * x ^ r)
              = algebraMap (R1 R₀ m) (Omega R₀ m) (q.coeff r) * (cΩ ^ (d - 1 - r) * cΩ ^ r) * x ^ r := by ring
            _ = algebraMap (R1 R₀ m) (Omega R₀ m) (q.coeff r) * cΩ ^ (d - 1) * x ^ r := by
                rw [← pow_add, hexp]
            _ = cΩ ^ (d - 1) * (algebraMap (R1 R₀ m) (Omega R₀ m) (q.coeff r) * x ^ r) := by ring
        · change (cΩ * x) ^ d = cΩ ^ (d - 1) * (cΩ * x ^ d)
          rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd1]
      rw [hcalc, hq_root, mul_zero]
    have hneg_int : IsIntegral (R1 R₀ m)
        (-(algebraMap (R1 R₀ m) (Omega R₀ m) c * betaPoint h𝔭 hdim σ i.succ)) :=
      ⟨pMonic, hpMonic_monic, hpMonic_root⟩
    simpa using hneg_int.neg

end LinearFactors

end Nesterenko1996.ChowForm
