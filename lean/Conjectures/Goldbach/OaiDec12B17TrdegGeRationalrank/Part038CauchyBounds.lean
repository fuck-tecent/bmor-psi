import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.LinearAlgebra.Matrix.Toeplitz
section

/-!
# Truncated multiplication and Taylor translation

Block Toeplitz matrices implement multiplication by a matrix of formal power series. These
identities give their composition and determinant and the interaction with translation.
-/

noncomputable section

open Matrix (one_kronecker_one mul_kronecker_mul det_kronecker det_one det_of_isUpperTriangular)
namespace OAI.LinearAlgebra.Matrix
open OAI.NumberTheory.Transcendence.MumfordTate.L Matrix PowerSeries
open Equiv (Perm)
open scoped Kronecker

section
variable {m : Type}

/-- Truncated multiplication by a matrix of formal power series. -/
abbrev truncatedMul (D : ℕ) (F : Matrix m m (PowerSeries ℂ)) :
    Matrix (Fin D × m) (Fin D × m) ℂ :=
  conv D D F

/-- Translation by `x` on Taylor coefficient slots. -/
def translateJet (m : Type) [DecidableEq m] (D : ℕ) (x : ℂ) : Matrix (Fin D × m) (Fin D × m) ℂ :=
  shiftMatrix D D x ⊗ₖ 1

variable [DecidableEq m] [Fintype m]

/-- Constant permutation on each jet slot. -/
def permuteJets (D : ℕ) : Perm m →* GL (Fin D × m) ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun e => (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ e.pmat ℂ
    map_one' := by simp only [Equiv.pmat_one, one_kronecker_one]
    map_mul' := by
      intro e f
      simp only [Equiv.pmat_mul_perm, ← mul_kronecker_mul, mul_one]
  }

lemma permuteJets_val (D : ℕ) (e : Perm m) : (permuteJets D e).val = 1 ⊗ₖ e.pmat ℂ := rfl

end

variable {m : Type} (D : ℕ)

lemma truncatedMul_apply (F : Matrix m m ℂ⟦X⟧) (i j : Fin D × m) :
    truncatedMul D F i j =
      if j.1.val ≤ i.1.val then coeff (i.1.val - j.1.val) (F i.2 j.2) else 0 :=
  rfl

lemma truncatedMul_mul [Fintype m] (F G : Matrix m m ℂ⟦X⟧) :
    truncatedMul D (F * G) = truncatedMul D F * truncatedMul D G :=
  (conv_mul_conv le_rfl F G).symm

lemma truncatedMul_C (A : Matrix m m ℂ) : truncatedMul D (A.map C) = 1 ⊗ₖ A :=
  conv_map_C A

variable [DecidableEq m]

lemma truncatedMul_one : truncatedMul D (1 : Matrix m m ℂ⟦X⟧) = 1 :=
  conv_one

@[simp] lemma translateJet_zero : translateJet m D 0 = 1 := by
  rw [translateJet, shiftMatrix_zero, one_kronecker_one]

variable [Fintype m]

lemma truncatedMul_pmat (e : Perm m) : truncatedMul D (e.pmat ℂ⟦X⟧) = (permuteJets D e).val := by
  simpa only [Equiv.pmat_map, permuteJets_val] using truncatedMul_C D (e.pmat ℂ)

lemma translateJet_add (x y : ℂ) : translateJet m D (x + y) = translateJet m D x * translateJet m D y := by
  unfold translateJet
  rw [← mul_kronecker_mul, shiftMatrix_mul_shiftMatrix _ le_rfl, mul_one]

lemma commute_permuteJets_translateJet (e : Perm m) (x : ℂ) :
    Commute (permuteJets D e).val (translateJet m D x) := by
  simp only [Commute, SemiconjBy, permuteJets_val, translateJet, ← mul_kronecker_mul, one_mul, mul_one]

lemma det_translateJet (x : ℂ) : (translateJet m D x).det = 1 := by
  rw [translateJet, det_kronecker, det_of_isUpperTriangular]
  · simp [shiftMatrix]
  · exact fun i j h => by
      have hj : j.val < i.val := h
      simp [shiftMatrix, Nat.choose_eq_zero_of_lt hj]

lemma det_truncatedMul (F : Matrix m m ℂ⟦X⟧) :
    (truncatedMul D F).det = (F.map constantCoeff).det ^ D := by
  let φ (i : Fin D × m) := OrderDual.toDual i.1
  have ht (G : Matrix m m ℂ⟦X⟧) : (truncatedMul D G).BlockTriangular φ :=
    fun _ _ h => ite_eq_right (not_le_of_gt (show _ < _ from h))
  let A := F.map constantCoeff
  have he (a) : (truncatedMul D F).toSquareBlock φ a = (truncatedMul D (A.map C)).toSquareBlock φ a := by
    ext ⟨⟨b, i⟩, hb⟩ ⟨⟨c, j⟩, hc⟩
    have eq : b = c := hb.trans hc.symm
    change truncatedMul D F (b,i) (c,j) = truncatedMul D (A.map C) (b,i) (c,j)
    simp [eq, truncatedMul_apply, coeff_zero_eq_constantCoeff_apply, A]
  have E : (truncatedMul D F).det = (truncatedMul D (A.map C)).det := by
    rw [(ht F).det, (ht _).det]
    simp only [he]
  rw [E, truncatedMul_C, det_kronecker, det_one, one_pow, one_mul, Fintype.card_fin]

end OAI.LinearAlgebra.Matrix

end
end

-- OAI.Analysis.Fourier.SpectralProjectors
section

/-!
# Spectral projectors of finite additive actions

The character averages of a permutation action are orthogonal idempotents. Their generating
matrix is multiplicative and transforms by relabeling under a change of marking.
-/

noncomputable section

namespace OAI.Analysis.Fourier
open Matrix
open Equiv (Perm)

variable {N : ℕ} [NeZero N] {ζ : ℂ} {J m : Type}

section
variable [DecidableEq m] [Fintype J] [DecidableEq J]

/-- The Fourier projector onto the given frequency of the additive action. -/
def spectralProjector (ζ : ℂ) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) : Matrix m m ℂ :=
  (Fintype.card (J → ZMod N) : ℂ)⁻¹ •
    ∑ d, (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat ℂ

/-- The generating matrix whose coefficients are the Fourier projectors. -/
def characterMatrix {A : Type*} [CommSemiring A] [Algebra ℂ A] (ζ : ℂ) (P : (J → ZMod N) → Perm m) (v : J → A) : Matrix m m A :=
  ∑ j : J → ZMod N, (∏ k, (v k) ^ (j k).val) • (spectralProjector ζ P j).map (algebraMap ℂ A)

end

/-! ## Scalar phases -/

section
variable (hζ : IsPrimitiveRoot ζ N)
include hζ

lemma powVal_add (x y : ZMod N) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_add_eq_mul _ _

lemma powVal_nsmul (n : ℕ) (x : ZMod N) :
    ζ ^ (n • x).val = (ζ ^ x.val) ^ n :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_nsmul_eq_pow _ _

lemma powVal_mul (x y : ZMod N) :
    ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
  rw [← powVal_nsmul hζ, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm y]

lemma powVal_sum (s : Finset J) (f : J → ZMod N) :
    ζ ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, ζ ^ (f j).val := by
  classical
  induction s using Finset.induction_on <;> simp_all [powVal_add hζ]

lemma powVal_eq_one (x : ZMod N) : ζ ^ x.val = 1 ↔ x = 0 :=
  AddChar.IsPrimitive.zmod_char_eq_one_iff N
    (AddChar.zmodChar_primitive_of_primitive_root N hζ) x

omit [NeZero N] in
lemma powVal_primitive (χ : (ZMod N)ˣ) : IsPrimitiveRoot (ζ ^ χ.val.val) N :=
  hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime χ)

variable [Fintype J] [DecidableEq J]

-- Orthogonality of the additive characters indexed by frequency tuples.
private lemma sum_powVal_dot (j : J → ZMod N) :
    ∑ d : J → ZMod N, ζ ^ (j ⬝ᵥ d).val =
      if j = 0 then (Fintype.card (J → ZMod N) : ℂ) else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  rw [ite_eq_right hj]
  let ψ : AddChar (J → ZMod N) ℂ :=
    { toFun := fun d => ζ ^ (j ⬝ᵥ d).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro a b; simp only [dotProduct_add, powVal_add hζ] }
  change ∑ d, ψ d = 0
  rw [AddChar.sum_eq_zero_iff_ne_zero]
  intro he
  apply hj
  funext k
  have : ψ (Pi.single k 1) = 1 := by rw [he]; rfl
  change ζ ^ (j ⬝ᵥ (Pi.single k 1)).val = 1 at this
  simpa using (powVal_eq_one hζ _).mp this

end

/-! ## Fourier projectors -/

variable [Fintype J] [DecidableEq J] [DecidableEq m]

section

variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (hP : ∀ d e, P (d + e) = P d * P e)
include hζ hP

lemma sum_spectralProjector : ∑ j, spectralProjector ζ P j = 1 := by
  have hp : P 0 = 1 := by simpa using (hP 0 0).symm
  unfold spectralProjector
  rw [← Finset.smul_sum, Finset.sum_comm]
  have key (j d : J → ZMod N) : -(j ⬝ᵥ d) = (-d) ⬝ᵥ j := by
    rw [neg_dotProduct, dotProduct_comm j]
  simp_rw [key, ← Finset.sum_smul, sum_powVal_dot hζ]
  simp [ite_smul, hp, smul_smul]

variable [Fintype m]

lemma pmat_mul_spectralProjector (d j : J → ZMod N) :
    (P d).pmat ℂ * spectralProjector ζ P j = (ζ ^ (j ⬝ᵥ d).val) • spectralProjector ζ P j := by
  unfold spectralProjector
  rw [Matrix.mul_smul, smul_comm (ζ ^ _), Matrix.mul_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun e => ?_
  rw [Matrix.mul_smul, show Equiv.addLeft d e = d + e from rfl, hP, Equiv.pmat_mul_perm, smul_smul,
      ← powVal_add hζ, dotProduct_add, neg_add, add_neg_cancel_left]

lemma spectralProjector_eq_zero {d j : J → ZMod N}
    (hd : P d = 1) (hne : j ⬝ᵥ d ≠ 0) :
    spectralProjector ζ P j = 0 := by
  have hzero : (ζ ^ (j ⬝ᵥ d).val - 1) • spectralProjector ζ P j = 0 := by
    rw [sub_smul, ← pmat_mul_spectralProjector hζ hP, hd, Equiv.pmat_one, one_mul, one_smul, sub_self]
  rwa [smul_eq_zero, sub_eq_zero, powVal_eq_one hζ, or_iff_right hne] at hzero

lemma spectralProjector_mul (j k : J → ZMod N) :
    spectralProjector ζ P j * spectralProjector ζ P k = if j = k then spectralProjector ζ P j else 0 := by
  have key (d : J → ZMod N) :
      -(j ⬝ᵥ d) + k ⬝ᵥ d = (k - j) ⬝ᵥ d := by
    rw [sub_dotProduct, sub_eq_neg_add]
  conv_lhs => lhs; rw [spectralProjector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, pmat_mul_spectralProjector hζ hP, smul_smul, ← powVal_add hζ, key]
  simp only [← Finset.sum_smul, sum_powVal_dot hζ, sub_eq_zero, eq_comm (a := k)]
  split_ifs
  · subst k
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [zero_smul, smul_zero]

end

/-! ## RegisterFamily -/

variable {A : Type*} [CommSemiring A] [Algebra ℂ A]

section

variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (hP : ∀ d e, P (d + e) = P d * P e)
include hζ hP

variable [Fintype m]

lemma characterMatrix_one : characterMatrix ζ P (1 : J → A) = 1 := by
  simp only [characterMatrix, Pi.one_apply, one_pow, Finset.prod_const_one, one_smul,
    ← RingHom.mapMatrix_apply, ← map_sum, sum_spectralProjector hζ hP, map_one]

lemma characterMatrix_mul (v w : J → A) : characterMatrix ζ P (v * w) = characterMatrix ζ P v * characterMatrix ζ P w := by
  unfold characterMatrix
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, spectralProjector_mul hζ hP]
  rw [Fintype.sum_eq_single j]
  · simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, ite_true]
  · intro k hk
    rw [ite_eq_right (Ne.symm hk), Matrix.map_zero _ (map_zero _), smul_zero]

lemma characterMatrix_phase (d : J → ZMod N) :
    characterMatrix ζ P (fun k => algebraMap ℂ A (ζ ^ (d k).val)) = (P d).pmat A := by
  calc
    _ = ∑ j, ((P d).pmat ℂ * spectralProjector ζ P j).map (algebraMap ℂ A) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pmat_mul_spectralProjector hζ hP, dotProduct_comm j, dotProduct, powVal_sum hζ]
      simp only [powVal_mul hζ, ← map_pow, ← map_prod]
      ext
      simp only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul]
    _ = _ := by
      simp_rw [← RingHom.mapMatrix_apply]
      rw [← map_sum, ← Matrix.mul_sum, sum_spectralProjector hζ hP, mul_one,
          RingHom.mapMatrix_apply, Equiv.pmat_map]

end

/-! ## Naturality -/

lemma map_spectralProjector (σ : ℂ →+* ℂ) (ζ : ℂ) (P : (J → ZMod N) → Perm m) (j) :
    (spectralProjector ζ P j).map σ = spectralProjector (σ ζ) P j := by
  ext
  simp [spectralProjector, Matrix.sum_apply, Equiv.pmat_apply, apply_ite σ]

lemma map_characterMatrix {B : Type*} [CommSemiring B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B)
    (ζ : ℂ) (P : (J → ZMod N) → Perm m) (v : J → A) :
    (characterMatrix ζ P v).map σ = characterMatrix ζ P (σ ∘ v) := by
  ext
  simp [characterMatrix, Matrix.sum_apply]

/-! ## Covariance -/

variable [Fintype m]
variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (χ : (ZMod N)ˣ) (e : Perm J) (g : Perm m)
  (hg : ∀ d, g * P d = P ((χ⁻¹).val • (d ∘ e)) * g)
include hζ hg

lemma spectralProjector_relabel (j : J → ZMod N) :
    g.pmat ℂ * spectralProjector ζ P j = spectralProjector (ζ ^ χ.val.val) P (j ∘ e) * g.pmat ℂ := by
  unfold spectralProjector
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  let ρ := Equiv.arrowCongr e.symm (Units.mulLeft χ⁻¹)
  refine Fintype.sum_equiv ρ _ _ fun d => ?_
  rw [show ρ d = (χ⁻¹).val • (d ∘ e) from rfl,
      ← powVal_mul hζ, dotProduct_smul, comp_equiv_dotProduct_comp_equiv, smul_eq_mul,
      mul_neg, Units.mul_inv_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      ← Equiv.pmat_mul_perm, ← Equiv.pmat_mul_perm, hg]

lemma characterMatrix_relabel (v : J → A) :
    g.pmat A * characterMatrix ζ P v = characterMatrix (ζ ^ χ.val.val) P (v ∘ e) * g.pmat A := by
  unfold characterMatrix
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.pmat_map g (algebraMap ℂ A)]
  let ρ := Equiv.arrowCongr e.symm (Equiv.refl (ZMod N))
  refine Fintype.sum_equiv ρ _ _ fun j => ?_
  have hmon : ∏ k, ((v ∘ e) k) ^ ((j ∘ e) k).val = ∏ k, (v k) ^ (j k).val :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  rw [show ρ j = j ∘ e from rfl, hmon, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, spectralProjector_relabel hζ χ e g hg]

end OAI.Analysis.Fourier

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction
section

/-!
# Finite Fourier frames and jet transport

Additive characters split the permutation actions on sheet labels into spectral projectors.
Evaluating their generating matrices at chosen radical branches gives the frame. Truncated
multiplication and Taylor translation then give transport between two endpoints.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable {m : Type} {A : Type*}
variable [DecidableEq m] [CommSemiring A] [Algebra ℂ A]

/-- Scalar root coordinates for one endpoint. -/
structure EndpointRoots (s : Shape) (c : s.Code) (i : s.Q) (N : ℕ) where
  r : s.Q → ℂ
  w : s.Sheet c i (ZMod N) → ℂ

/-- Scalar roots are nonzero and compatible. -/
structure EndpointRoots.Good (a : EndpointRoots s c i N) (ζ : ℂ) : Prop where
  r_ne : ∀ j, a.r j ≠ 0
  w_ne : ∀ e, a.w e ≠ 0
  w_pow : ∀ e, (a.w e) ^ N = 1 - ζ ^ (-e.2).val * monoEval e.1.val a.r

/-- Expansion data at one endpoint. -/
structure EndpointSeries (s : Shape) (c : s.Code) (i : s.Q) (N : ℕ) where
  x : ℂ
  v : s.Q → (PowerSeries ℂ)ˣ
  w : s.Sheet c i (ZMod N) → (PowerSeries ℂ)ˣ

/-- Choose a power root with prescribed constant (fallback one). -/
def rootSeries (N : ℕ) (f : PowerSeries ℂ) (z : ℂ) : (PowerSeries ℂ)ˣ := by
  classical
  exact if h : ∃ y : (PowerSeries ℂ)ˣ, constantCoeff y.val = z ∧ y.val ^ N = f
    then h.choose else 1

/-- Expand scalar root coordinates at the center `a.r i ^ N`,
in the additive variable. -/
def EndpointRoots.expand (a : EndpointRoots s c i N) (ζ : ℂ) : EndpointSeries s c i N :=
  let v := fun j => rootSeries N (C (a.r j ^ N) + if j = i then X else 0) (a.r j)
  { x := a.r i ^ N
    v := v
    w := fun e => rootSeries N (1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => (v j).val)) (a.w e) }

@[simp] lemma EndpointRoots.expand_x (a : EndpointRoots s c i N) (ζ : ℂ) : (a.expand ζ).x = a.r i ^ N := rfl

variable [NeZero N]

variable [Fintype m]

section
variable (p : GL s.Wire (ZMod N) →* Perm m)

def sheetAction (c : s.Code) (i : s.Q) (d : s.Sheet c i (ZMod N) → ZMod N) : Perm m :=
  p (s.G c i d)

def translationAction (i : s.Q) (d : Unit → ZMod N) : Perm m :=
  p (s.trans (Pi.single i (d ())))

def frameMatrix (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) : Matrix m m A :=
  characterMatrix ζ (sheetAction p c i) w * characterMatrix ζ (translationAction p i) (fun _ => r)

def frameMatrixInv [Inv A] (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) : Matrix m m A :=
  characterMatrix ζ (translationAction p i) (fun _ => r⁻¹) * characterMatrix ζ (sheetAction p c i) w⁻¹

end

variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Perm m) (ζ : ℂ)

/-- From endpoint `a` to endpoint `b`. -/
def transitionMatrix (a b : EndpointSeries s c i N) : Matrix (Fin D × m) (Fin D × m) ℂ :=
  truncatedMul D (frameMatrix p ζ (b.v i).val (fun e => (b.w e).val)) *
  translateJet m D (b.x - a.x) *
  truncatedMul D (frameMatrixInv p ζ (a.v i).val (fun e => (a.w e).val))

/-- `gate` as a unit (fallback one). -/
def transitionUnit (a b : EndpointSeries s c i N) : GL (Fin D × m) ℂ := by
  classical
  exact if h : IsUnit (transitionMatrix D p ζ a b) then h.unit else 1

def rootTransport (a b : EndpointRoots s c i N) : GL (Fin D × m) ℂ :=
  transitionUnit D p ζ (a.expand ζ) (b.expand ζ)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TorusFrames
section

/-!
# Analytic branches of torus Fourier frames

Logarithms of torus and sheet coordinates specify the endpoint roots used for analytic
continuation and for the corresponding transition matrix.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open Polylogarithm Matrix

variable {s : Shape} (c : s.Code) (i : s.Q)

def analyticRoots (N : ℕ) (x : s.Q → ℂ) : EndpointRoots s c i N where
  r j := spin (x j / N)
  w j := spin (principalSheetLog (dot j.1.val x) j.2 / N)

variable {N : ℕ} [NeZero N]

lemma analyticRoots_good {x : s.Q → ℂ}
    (h : ∀ a ∈ s.active c i, ‖spin (dot a x)‖ < 1) :
    (analyticRoots c i N x).Good (spin (1 / N)) := by
  refine ⟨fun _ => spin_ne _, fun _ => spin_ne _, ?_⟩
  intro j
  unfold analyticRoots
  dsimp
  rw [spin_div_pow, spin_principalSheetLog (h j.1.val j.1.property), sheetFactor_dot]

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Arch jet gate. -/
def torusTransport (D : ℕ) (p : GL s.Wire (ZMod N) →* Equiv.Perm m)
    (x y : s.Q → ℂ) : GL (Fin D × m) ℂ :=
  rootTransport D p (spin (1 / N)) (analyticRoots c i N x) (analyticRoots c i N y)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBounds
section

/-!
# Cauchy bounds for Fourier transport

Sampling on two outer annuli supplies the Cauchy bounds for the analytic data of a transition.
The same estimates control the normalized logarithmic determinant.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open Polylogarithm Shape OAI.NumberTheory.Transcendence.Schanuel Presentation Leakage Matrix Filter
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {s : Shape} {c : s.Code} {i : s.Q}
  {N : ℕ} [NeZero N]

abbrev Action (s : Shape) (N : ℕ) (V : ThermalReg w) :=
  ∀ a, GL s.Wire (ZMod N) →* Equiv.Perm (V a)

variable {V : ThermalReg w}

def stitch (p : Action s N V) (t : s.Label c i N) : Mask V where
  good := t.good
  perm z a := p a (t.jump z)
  locally_eq z hz := (t.loc_jump z hz).mono fun _ h => ⟨h.1, by rw [h.2]⟩
  finite := (Set.finite_range (fun g a => p a g)).subset (by
    rintro _ ⟨_, _, rfl⟩
    exact ⟨_, rfl⟩)

def masks (p : Action s N V) (m : Finset (s.Label c i N)) : Finset (Mask V) := by
  classical exact m.image (stitch p)

lemma mem_masks (p : Action s N V) (m : Finset (s.Label c i N)) (t : Mask V) :
    t ∈ masks p m ↔ ∃ u ∈ m, stitch p u = t := by
  classical exact Finset.mem_image

/-- Tower blueprints. -/
def CauchyTransportEstimates : Prop :=
  ∀ {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
    (c : s.Code) (i : s.Q) (V : ThermalReg w) (p : Action s N V)
    (D : ι → ℕ) [∀ a, NeZero (D a)] (x y : ι → s.Q → ℂ)
    (m : Bool → Finset (s.Label c i N)) (η H B : ℝ),
    100 ≤ H → 1 ≤ B → Tuned w D η H →
    (∀ᶠ a in w.U, ‖spin (x a i)‖ ≤ Real.exp H ∧ ‖spin (y a i)‖ ≤ Real.exp H ∧
      HasLogDisks H B (m false) (x a) (x a) ∧ HasLogDisks H B (m true) (x a) (y a)) →
    let g := fun a => (torusTransport c i (D a) (p a) (x a) (y a)).val
    Nonempty (AnalyticData V D (fun _ => ⊤) η H (fun b => masks p (m b)) g) ∧
      Tendsto (fun a => w.temp a * Real.log ‖(g a).det‖ / Fintype.card (Fin (D a) × V a))
        w.U (𝓝 0)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end
