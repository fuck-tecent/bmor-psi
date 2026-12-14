import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part005SmallDivisors
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part038CauchyBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part054MomentFlags

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma eqMulInv17 {G : Type*} [Group G] {a b c : G} : a = b * c⁻¹ ↔ a * c = b := eq_mul_inv_iff_mul_eq

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RadicalBranches
section

/-!
# Distinguished roots of sheet coordinates

Choose endpoint roots using absolute-value branch conditions and prove their compatibility with
the sheet equations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open PolyAction Polylogarithm

variable {s : Shape} {N : ℕ} {c : s.Code} {i : s.Q}

def rise (ζ : ℂ) (r : s.Q → ℂ) (j : s.Sheet c i (ZMod N)) : ℂ :=
  -(ζ ^ (-j.2).val * monoEval j.1.val r)

/-- Input recipe at one site for an arithmetic port. -/
def endpointFamily (c : s.Code) (i : s.Q) (N : ℕ)
    (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) (r : s.Q → ℂ) : EndpointRoots s c i N where
  r := r
  w j := Radicals.branchRoot N v (rise ζ r j)

namespace EndpointRoots

structure Settled (a : EndpointRoots s c i N) (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) : Prop where
  ne (q) : a.r q ≠ 0
  branch (j) : Radicals.Branch N v (rise ζ a.r j) (a.w j)

variable {a : EndpointRoots s c i N} {v : AbsoluteValue ℂ ℝ} {ζ : ℂ} [NeZero N]

lemma Settled.good (h : a.Settled v ζ) : a.Good ζ :=
  ⟨h.ne, fun j => (h.branch j).ne, fun j => by
    rw [(h.branch j).pow, rise, sub_eq_add_neg]⟩

end EndpointRoots

lemma endpointRoots_compatible [NeZero N] {v : AbsoluteValue ℂ ℝ} {ζ : ℂ} {r : s.Q → ℂ}
    (hζ : IsPrimitiveRoot ζ N) (tame : Radicals.Tame N v)
    (hne : ∀ q, r q ≠ 0) (small : ∀ a ∈ s.active c i, v (monoEval a r) < 1) :
    (endpointFamily c i N v ζ r).Settled v ζ := by
  refine ⟨hne, fun j => Radicals.branchRoot_spec tame ?_⟩
  have h : v ζ = 1 := by
    apply pow_left_inj₀ (v.nonneg _) zero_le_one (NeZero.ne N) |>.mp
    rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]
  rw [rise, v.map_neg, map_mul, map_pow, h, one_pow, one_mul]
  exact small _ j.1.property

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RootExpansions
section

/-!
# Formal series for endpoint roots

Compatible nonzero endpoint roots determine unique formal expansions with the prescribed
constant coefficients and prescribed powers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N]

lemma rooted_spec {f : ℂ⟦X⟧} {z : ℂ}
    (hz : z ≠ 0) (h : z ^ N = constantCoeff f) :
    constantCoeff (rootSeries N f z).val = z ∧ (rootSeries N f z).val ^ N = f := by
  -- Existence: adapt OAI.NumberTheory.Transcendence.MumfordTate.Puiseux.exists_root_unit,
  -- specifying the residue root.
  have hn := NeZero.ne N
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C f hn) (C z)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, h])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [hz, hn])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  have hvu : IsUnit v := by rw [isUnit_iff_constantCoeff, h']; exact hz.isUnit
  have hex : ∃ y : (PowerSeries ℂ)ˣ, constantCoeff y.val = z ∧ y.val ^ N = f :=
    ⟨hvu.unit, h', by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩
  rw [rootSeries, dite_eq_left hex]
  exact hex.choose_spec

namespace EndpointRoots.Good

variable {a : EndpointRoots s c i N} {ζ : ℂ} (h : a.Good ζ)
include h

private lemma v_spec (j : s.Q) :
    constantCoeff ((a.expand ζ).v j).val = a.r j ∧
    ((a.expand ζ).v j).val ^ N = C (a.r j ^ N) + if j = i then X else 0 :=
  rooted_spec (h.r_ne j) (by split <;> simp)

lemma v_cc (j : s.Q) :
    constantCoeff ((a.expand ζ).v j).val = a.r j :=
  (v_spec h j).1

lemma v_expand_pow (j : s.Q) :
    ((a.expand ζ).v j).val ^ N = C (a.r j ^ N) + if j = i then X else 0 :=
  (v_spec h j).2

private lemma w_spec (e : s.Sheet c i (ZMod N)) :
    constantCoeff ((a.expand ζ).w e).val = a.w e ∧
    ((a.expand ζ).w e).val ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val) := by
  refine rooted_spec (h.w_ne e) ?_
  rw [h.w_pow e, map_sub, map_one, map_mul, constantCoeff_C, map_monoEval]
  exact congrArg (fun r => 1 - ζ ^ (-e.2).val * monoEval e.1.val r)
    (funext h.v_cc).symm

lemma w_cc (e : s.Sheet c i (ZMod N)) :
    constantCoeff ((a.expand ζ).w e).val = a.w e :=
  (w_spec h e).1

lemma w_expand_pow (e : s.Sheet c i (ZMod N)) :
    ((a.expand ζ).w e).val ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val) :=
  (w_spec h e).2

lemma v_eq (j : s.Q) (f : ℂ⟦X⟧) (hc : constantCoeff f = a.r j)
    (hp : f ^ N = C (a.r j ^ N) + if j = i then X else 0) :
    ((a.expand ζ).v j).val = f :=
  Radicals.eq_of_pow ((h.v_cc j).trans hc.symm) (by rw [h.v_cc j]; exact h.r_ne j)
    ((h.v_expand_pow j).trans hp.symm)

lemma v_of_ne {j : s.Q} (hj : j ≠ i) : ((a.expand ζ).v j).val = C (a.r j) :=
  h.v_eq _ _ (by simp) (by simp [hj])

lemma w_eq (e : s.Sheet c i (ZMod N)) (f : ℂ⟦X⟧) (hc : constantCoeff f = a.w e)
    (hp : f ^ N = 1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => ((a.expand ζ).v j).val)) :
    ((a.expand ζ).w e).val = f :=
  Radicals.eq_of_pow ((h.w_cc e).trans hc.symm) (by rw [h.w_cc e]; exact h.w_ne e)
    ((h.w_expand_pow e).trans hp.symm)

end EndpointRoots.Good

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition
section

/-!
# Composition of Fourier frame transports

At a primitive root of unity, the transitions compose and invert. The determinant is the ratio
of endpoint frame determinants raised to the truncation degree.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet permuteJets truncatedMul_mul
  truncatedMul_one translateJet_zero truncatedMul_pmat translateJet_add
  commute_permuteJets_translateJet det_translateJet det_truncatedMul)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N] {m : Type}
variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Perm m)

lemma sheetAction_add (c : s.Code) (i : s.Q) (d e : s.Sheet c i (ZMod N) → ZMod N) :
    sheetAction p c i (d+e) = sheetAction p c i d * sheetAction p c i e := by
  rw [sheetAction, s.G_add, map_mul]; rfl

omit [NeZero N] in
lemma translationAction_add (i : s.Q) (d e : Unit → ZMod N) :
    translationAction p i (d+e) = translationAction p i d * translationAction p i e := by
  rw [translationAction, Pi.add_apply, Pi.single_add, s.trans_add, map_mul]; rfl

variable [Fintype m] [DecidableEq m]

section
variable {A : Type*} [CommRing A] [Algebra ℂ A]

lemma map_frameMatrix {B : Type*} [CommRing B] [Algebra ℂ B] (σ : A →ₐ[ℂ] B)
    (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (frameMatrix p ζ r w).map σ = frameMatrix p ζ (σ r) (σ ∘ w) := by
  rw [frameMatrix, Matrix.map_mul, map_characterMatrix, map_characterMatrix]
  rfl

variable [Inv A] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
include hζ

lemma frameMatrix_mul_inv {r : A} {w : s.Sheet c i (ZMod N) → A}
    (hr : r * r⁻¹ = 1) (hw : ∀ e, w e * (w e)⁻¹ = 1) :
    frameMatrix p ζ r w * frameMatrixInv p ζ r w = 1 := by
  unfold frameMatrix frameMatrixInv
  rw [← mul_assoc, mul_assoc (characterMatrix ζ (sheetAction p c i) _), ← characterMatrix_mul hζ (translationAction_add p i),
      show ((fun _ => r) * fun _ => r⁻¹) = (1 : Unit → A) from funext fun _ => hr,
      characterMatrix_one hζ (translationAction_add p i), mul_one, ← characterMatrix_mul hζ (sheetAction_add p c i),
      show w * w⁻¹ = 1 from funext hw, characterMatrix_one hζ (sheetAction_add p c i)]

lemma frameMatrixInv_mul {r : A} {w : s.Sheet c i (ZMod N) → A}
    (hr : r * r⁻¹ = 1) (hw : ∀ e, w e * (w e)⁻¹ = 1) :
    frameMatrixInv p ζ r w * frameMatrix p ζ r w = 1 :=
  mul_eq_one_comm.mp (frameMatrix_mul_inv p hζ hr hw)

end

abbrev seriesFrame (ζ : ℂ) (a : EndpointSeries s c i N) : Matrix m m ℂ⟦X⟧ :=
  frameMatrix p ζ (a.v i).val (fun e => (a.w e).val)

abbrev seriesFrameInv (ζ : ℂ) (a : EndpointSeries s c i N) : Matrix m m ℂ⟦X⟧ :=
  frameMatrixInv p ζ (a.v i).val (fun e => (a.w e).val)

lemma transitionMatrix_def (ζ : ℂ) (a b : EndpointSeries s c i N) :
    transitionMatrix D p ζ a b = truncatedMul D (seriesFrame p ζ b) * translateJet m D (b.x - a.x) * truncatedMul D (seriesFrameInv p ζ a) :=
  rfl

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)

lemma constantCoeff_seriesFrame {a : EndpointRoots s c i N} (ha : a.Good ζ) :
    (seriesFrame p ζ (a.expand ζ)).map constantCoeff = frameMatrix p ζ (a.r i) a.w := by
  let cc : ℂ⟦X⟧ →ₐ[ℂ] ℂ := { constantCoeff with commutes' := fun _ => constantCoeff_C _ }
  change (seriesFrame _ _ _).map cc = _
  rw [seriesFrame, map_frameMatrix,
      show cc (((a.expand ζ).v i).val) = _ from ha.v_cc i,
      show cc ∘ (fun e => ((a.expand ζ).w e).val) = a.w from funext ha.w_cc]

include hζ

lemma seriesFrame_mul_inv (a : EndpointSeries s c i N) :
    seriesFrame p ζ a * seriesFrameInv p ζ a = 1 :=
  have hu (u : (ℂ⟦X⟧)ˣ) : u.val * (u.val)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (u.isUnit.map constantCoeff).ne_zero
  frameMatrix_mul_inv p hζ (hu _) (fun _ => hu _)

lemma seriesFrameInv_mul (a : EndpointSeries s c i N) :
    seriesFrameInv p ζ a * seriesFrame p ζ a = 1 :=
  mul_eq_one_comm.mp (seriesFrame_mul_inv p hζ a)

lemma constantCoeff_seriesFrameInv {a : EndpointRoots s c i N} (ha : a.Good ζ) :
    (seriesFrameInv p ζ (a.expand ζ)).map constantCoeff = frameMatrixInv p ζ (a.r i) a.w := by
  have hu := frameMatrix_mul_inv p hζ (mul_inv_cancel₀ (ha.r_ne i))
    (w := a.w) (fun e => mul_inv_cancel₀ (ha.w_ne e))
  conv_lhs => rw [← mul_one ((seriesFrameInv _ _ _).map _), ← hu]
  rw [← mul_assoc, ← constantCoeff_seriesFrame p ha, ← Matrix.map_mul, seriesFrameInv_mul p hζ,
      Matrix.map_one _ (map_zero _) (map_one _), one_mul]

lemma transitionMatrix_self (a : EndpointSeries s c i N) : transitionMatrix D p ζ a a = 1 := by
  rw [transitionMatrix_def, sub_self, translateJet_zero, mul_one, ← truncatedMul_mul, seriesFrame_mul_inv p hζ, truncatedMul_one]

lemma transitionMatrix_mul_truncatedMul (a b : EndpointSeries s c i N) :
    transitionMatrix D p ζ a b * truncatedMul D (seriesFrame p ζ a) =
      truncatedMul D (seriesFrame p ζ b) * translateJet m D (b.x - a.x) := by
  rw [transitionMatrix_def, mul_assoc, ← truncatedMul_mul, seriesFrameInv_mul p hζ, truncatedMul_one, mul_one]

lemma transitionMatrix_mul (a b u : EndpointSeries s c i N) :
    transitionMatrix D p ζ b u * transitionMatrix D p ζ a b = transitionMatrix D p ζ a u := by
  rw [transitionMatrix_def _ _ _ a b, ← mul_assoc, ← mul_assoc, transitionMatrix_mul_truncatedMul _ _ hζ,
      mul_assoc (truncatedMul _ _), ← translateJet_add, sub_add_sub_cancel]
  rfl

lemma transitionUnit_val (a b : EndpointSeries s c i N) : (transitionUnit D p ζ a b).val = transitionMatrix D p ζ a b := by
  have hu : IsUnit (transitionMatrix D p ζ a b) := ⟨⟨transitionMatrix D p ζ a b, transitionMatrix D p ζ b a,
    by rw [transitionMatrix_mul _ _ hζ, transitionMatrix_self _ _ hζ],
    by rw [transitionMatrix_mul _ _ hζ, transitionMatrix_self _ _ hζ]⟩, rfl⟩
  rw [transitionUnit, dite_eq_left hu]
  rfl

lemma rootTransport_val (a b : EndpointRoots s c i N) :
    (rootTransport D p ζ a b).val = transitionMatrix D p ζ (a.expand ζ) (b.expand ζ) :=
  transitionUnit_val D p hζ _ _

lemma rootTransport_self (a : EndpointRoots s c i N) : rootTransport D p ζ a a = 1 :=
  Units.ext ((rootTransport_val D p hζ a a).trans (transitionMatrix_self D p hζ _))

lemma rootTransport_mul (a b u : EndpointRoots s c i N) :
    rootTransport D p ζ b u * rootTransport D p ζ a b = rootTransport D p ζ a u := by
  apply Units.ext
  rw [Units.val_mul, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ, transitionMatrix_mul _ _ hζ]

lemma rootTransport_inv (a b : EndpointRoots s c i N) :
    (rootTransport D p ζ a b)⁻¹ = rootTransport D p ζ b a := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [rootTransport_mul _ _ hζ, rootTransport_self _ _ hζ]

lemma det_rootTransport {a b : EndpointRoots s c i N} (ha : a.Good ζ) (hb : b.Good ζ) :
    (rootTransport D p ζ a b).val.det =
      (frameMatrix p ζ (b.r i) b.w).det ^ D * (frameMatrixInv p ζ (a.r i) a.w).det ^ D := by
  rw [rootTransport_val _ _ hζ, transitionMatrix_def, det_mul, det_mul, det_translateJet, mul_one,
      det_truncatedMul, det_truncatedMul, constantCoeff_seriesFrame p hb, constantCoeff_seriesFrameInv p hζ ha]

/-- To splice gate covariance at the two endpoints, the right permutation of the
mast must agree; the left permutations can be different. -/
lemma transitionMatrix_relabel {ζ' : ℂ} (hζ' : IsPrimitiveRoot ζ' N)
    {a b a' b' : EndpointSeries s c i N} (hx : a'.x = a.x) (hy : b'.x = b.x)
    (g h k : Perm m)
    (ha : g.pmat ℂ⟦X⟧ * seriesFrame p ζ a = seriesFrame p ζ' a' * k.pmat ℂ⟦X⟧)
    (hb : h.pmat ℂ⟦X⟧ * seriesFrame p ζ b = seriesFrame p ζ' b' * k.pmat ℂ⟦X⟧) :
    (permuteJets D h).val * transitionMatrix D p ζ a b = transitionMatrix D p ζ' a' b' * (permuteJets D g).val := by
  have hu : IsUnit (truncatedMul D (seriesFrame p ζ a)) := ⟨⟨truncatedMul D (seriesFrame p ζ a), truncatedMul D (seriesFrameInv p ζ a),
    by rw [← truncatedMul_mul, seriesFrame_mul_inv p hζ, truncatedMul_one],
    by rw [← truncatedMul_mul, seriesFrameInv_mul p hζ, truncatedMul_one]⟩, rfl⟩
  apply hu.mul_left_inj.mp
  rw [mul_assoc, mul_assoc, transitionMatrix_mul_truncatedMul _ _ hζ, ← mul_assoc (permuteJets _ _).val,
      ← truncatedMul_pmat, ← truncatedMul_pmat, ← truncatedMul_mul, ← truncatedMul_mul, ha, hb,
      truncatedMul_mul, truncatedMul_mul, truncatedMul_pmat, ← mul_assoc (transitionMatrix _ _ _ _ _), transitionMatrix_mul_truncatedMul _ _ hζ',
      mul_assoc, mul_assoc, (commute_permuteJets_translateJet ..).eq, hx, hy]

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.MarkingCovariance
section

/-!
# Fourier frames under changes of marking

Changing the primitive root of unity and the coordinate roots acts by constant row and column
permutations. In a single-coordinate continuation, the return label gives the row action.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (permuteJets)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable [NeZero N] {m : Type} [Fintype m] [DecidableEq m]
variable (p : GL s.Wire (ZMod N) →* Perm m)

section
variable {A : Type*} [CommSemiring A] [Algebra ℂ A]
variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
variable (χ : (ZMod N)ˣ) (d : s.Q → ZMod N)
include hζ

private lemma relabel_sheetCharacterMatrix (w : s.Sheet c i (ZMod N) → A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (sheetAction p c i) w =
      characterMatrix (ζ ^ χ.val.val) (sheetAction p c i) (w ∘ s.relabel c i χ d) *
        (p (s.twist χ d)).pmat A := by
  apply characterMatrix_relabel hζ
  intro e
  rw [sheetAction, sheetAction, ← map_mul, ← map_mul, s.twist_mul_G]

private lemma relabel_translationCharacterMatrix (i : s.Q) (r : A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (translationAction p i) (fun _ => r) =
      characterMatrix (ζ ^ χ.val.val) (translationAction p i) (fun _ => r) * (p (s.twist χ d)).pmat A := by
  refine characterMatrix_relabel hζ χ 1 _ ?_ _
  intro e
  rw [translationAction, translationAction, ← map_mul, ← map_mul, s.twist_mul_trans, ← Pi.single_smul]
  rfl

private lemma relabel_translationCharacterMatrix' (i : s.Q) (r : A) :
    (p (s.twist χ d)).pmat A * characterMatrix ζ (translationAction p i) (fun _ => r) =
      characterMatrix (ζ ^ χ.val.val) (translationAction p i) (fun _ => algebraMap ℂ A (ζ ^ (d i).val) * r) *
        (p (s.twist χ (d - Pi.single i (d i)))).pmat A := by
  let d₀ := d - Pi.single i (d i)
  have eq : p (s.twist χ d) = p (s.twist χ d₀) * translationAction p i (fun _ => d i) := by
    rw [translationAction, ← map_mul]
    unfold Shape.twist
    rw [mul_assoc, ← s.trans_add, show d₀ + Pi.single i (d i) = d from sub_add_cancel ..]
  rw [eq, Equiv.pmat_mul_perm, ← characterMatrix_phase hζ (translationAction_add p i), mul_assoc,
      ← characterMatrix_mul hζ (translationAction_add p i)]
  exact relabel_translationCharacterMatrix p hζ χ d₀ i _

lemma frameMatrix_relabel (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (p (s.twist χ d)).pmat A * frameMatrix p ζ r w =
      frameMatrix p (ζ ^ χ.val.val) (algebraMap ℂ A (ζ ^ (d i).val) * r)
        (w ∘ s.relabel c i χ d) *
      (p (s.twist χ (d - Pi.single i (d i)))).pmat A := by
  unfold frameMatrix
  rw [← mul_assoc, relabel_sheetCharacterMatrix p hζ, mul_assoc, relabel_translationCharacterMatrix' p hζ, mul_assoc]

lemma frameMatrix_sheetAction (δ : s.Sheet c i (ZMod N) → ZMod N)
    (r : A) (w : s.Sheet c i (ZMod N) → A) :
    (p (s.G c i δ)).pmat A * frameMatrix p ζ r w =
      frameMatrix p ζ r (fun j => algebraMap ℂ A (ζ ^ (δ j).val) * w j) := by
  unfold frameMatrix
  rw [← mul_assoc, ← sheetAction, ← characterMatrix_phase hζ (sheetAction_add p c i),
      ← characterMatrix_mul hζ (sheetAction_add p c i)]
  rfl

lemma frameMatrix_continue (t : ZMod N) (δ : s.Sheet c i (ZMod N) → ZMod N)
    {r r' : ℂ} {w w' : s.Sheet c i (ZMod N) → ℂ}
    (hr : r' = ζ ^ t.val * r)
    (hw : ∀ j, w' j = ζ ^ (δ j).val * w (s.relabel c i 1 (Pi.single i t) j)) :
    frameMatrix p ζ r' w' =
      (p (s.G c i δ * s.trans (Pi.single i t))).pmat ℂ * frameMatrix p ζ r w := by
  have h := frameMatrix_relabel p hζ 1 (Pi.single i t) r w
  have h1 : ζ ^ (1 : ZMod N).val = ζ := by
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]
  simp only [Shape.twist, inv_one, Shape.scale_one, one_mul, Units.val_one, h1,
    Pi.single_eq_same, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
    Shape.trans_zero, map_one, Equiv.pmat_one, mul_one] at h
  rw [hr, funext hw, map_mul, Equiv.pmat_mul_perm, mul_assoc, h, frameMatrix_sheetAction p hζ]
  rfl

lemma phase_monoEval (u : s.Q →₀ ℕ) :
    monoEval u (fun j => ζ ^ (d j).val) = ζ ^ (dot u d).val := by
  rw [monoEval_prod, dot_sum, powVal_sum hζ]
  simp_rw [← powVal_nsmul hζ, nsmul_eq_mul]

lemma relabel_mono (e : s.Sheet c i (ZMod N)) {v v' : s.Q → A}
    (hv : ∀ j, v' j = algebraMap ℂ A (ζ ^ (d j).val) * v j) :
    algebraMap ℂ A ((ζ ^ χ.val.val) ^ (-e.2).val) * monoEval e.1.val v' =
      algebraMap ℂ A (ζ ^ (-(s.relabel c i χ d e).2).val) *
        monoEval (s.relabel c i χ d e).1.val v := by
  have eq : v' = (fun j => algebraMap ℂ A (ζ ^ (d j).val)) * v := funext hv
  rw [eq, monoEval_mul, ← map_monoEval, phase_monoEval hζ, ← mul_assoc, ← map_mul,
      ← powVal_mul hζ, ← powVal_add hζ, mul_neg,
      show -(s.relabel c i χ d e).2 = -(χ.val * e.2) + dot e.1.val d by
        simp only [Shape.relabel_apply, sub_eq_add_neg, neg_add, neg_neg]]
  rfl

end

/-! ## Scalar marking -/

structure Mark (ζ ζ' : ℂ) (χ : (ZMod N)ˣ) (d : s.Q → ZMod N)
    (a a' : EndpointRoots s c i N) : Prop where
  old : a.Good ζ
  newStay : a'.Good ζ'
  gen : ζ' = ζ ^ χ.val.val
  r : ∀ j, a'.r j = ζ ^ (d j).val * a.r j
  w : ∀ e, a'.w e = a.w (s.relabel c i χ d e)

variable {ζ ζ' : ℂ} {χ : (ZMod N)ˣ} {a a' : EndpointRoots s c i N} {d : s.Q → ZMod N}

section
variable (h : Mark ζ ζ' χ d a a') (hζ : IsPrimitiveRoot ζ N)
include h hζ

omit [NeZero N] in
lemma Mark.r_N (j : s.Q) : a'.r j ^ N = a.r j ^ N := by
  rw [h.r, mul_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, one_mul]

omit [NeZero N] in
lemma Mark.x : (a'.expand ζ').x = (a.expand ζ).x :=
  h.r_N hζ i

lemma Mark.expand_v (j : s.Q) :
    ((a'.expand ζ').v j).val = C (ζ ^ (d j).val) * ((a.expand ζ).v j).val := by
  apply h.newStay.v_eq
  · rw [map_mul, constantCoeff_C, h.old.v_cc, ← h.r]
  rw [mul_pow, ← map_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, map_one, one_mul,
      h.old.v_expand_pow, h.r_N hζ]

lemma Mark.expand_w (e : s.Sheet c i (ZMod N)) :
    ((a'.expand ζ').w e).val = ((a.expand ζ).w (s.relabel c i χ d e)).val := by
  apply h.newStay.w_eq
  · rw [h.old.w_cc, h.w]
  obtain rfl := h.gen
  rw [h.old.w_expand_pow]
  exact congrArg (1 - ·)
    (relabel_mono hζ χ d e (v := fun j => ((a.expand ζ).v j).val)
      (v' := fun j => ((a'.expand _).v j).val) (h.expand_v hζ)).symm

lemma Mark.seriesFrame_relabel :
    (p (s.twist χ d)).pmat ℂ⟦X⟧ * seriesFrame p ζ (a.expand ζ) =
      seriesFrame p ζ' (a'.expand ζ') * (p (s.twist χ (d - Pi.single i (d i)))).pmat ℂ⟦X⟧ := by
  obtain rfl := h.gen
  rw [seriesFrame, frameMatrix_relabel p hζ, seriesFrame, h.expand_v hζ, funext (h.expand_w hζ)]
  rfl

end

lemma rootTransport_relabel (D : ℕ) (hζ : IsPrimitiveRoot ζ N)
    {b b' : EndpointRoots s c i N} {e : s.Q → ZMod N}
    (ha : Mark ζ ζ' χ d a a') (hb : Mark ζ ζ' χ e b b')
    (hde : ∀ j, j ≠ i → d j = e j) :
    rootTransport D p ζ' a' b' =
      permuteJets D (p (s.twist χ e)) * rootTransport D p ζ a b * (permuteJets D (p (s.twist χ d)))⁻¹ := by
  have hζ' : IsPrimitiveRoot ζ' N := ha.gen.symm ▸ powVal_primitive hζ χ
  have he : d - Pi.single i (d i) = e - Pi.single i (e i) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, hde j hj]
  apply eqMulInv17.mpr
  symm
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rootTransport_val _ _ hζ, rootTransport_val _ _ hζ']
  refine transitionMatrix_relabel _ _ hζ hζ' (ha.x hζ) (hb.x hζ) _ _ _ (ha.seriesFrame_relabel p hζ) ?_
  rw [he]
  exact hb.seriesFrame_relabel p hζ

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.BranchCovariance
section

/-!
# Covariance of radical branches

Distinguished roots match after relabeling a change of marking. The matching roots give the
corresponding covariance of endpoint transport.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (permuteJets)
open Polylogarithm Matrix

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}

namespace EndpointRoots

/-- Conditional branch rule. -/
structure Ready (a : EndpointRoots s c i N) (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) : Prop where
  ne (q) : a.r q ≠ 0
  branch (j) : v (rise ζ a.r j) < 1 → Radicals.Branch N v (rise ζ a.r j) (a.w j)

lemma Settled.ready {a : EndpointRoots s c i N} {v ζ} (h : a.Settled v ζ) : a.Ready v ζ :=
  ⟨h.ne,fun j _ => h.branch j⟩

end EndpointRoots

variable [NeZero N]

lemma analyticRoots_ready (c : s.Code) (i : s.Q) (x : s.Q → ℂ)
    {v : AbsoluteValue ℂ ℝ} (hv : ∀ z, v z = ‖z‖) :
    (analyticRoots c i N x).Ready v (spin (1 / N)) := by
  refine ⟨fun _ => spin_ne _, fun j hj => ?_⟩
  have hfoil : 1 + rise (spin (1 / N)) (analyticRoots c i N x).r j = sheetFactor (dot j.1.val x) j.2 := by
    rw [sheetFactor_dot, sub_eq_add_neg]
    rfl
  have h := Radicals.Branch.of_arch (N := N) hv hj
  rewrite [hfoil] at h
  change Radicals.Branch _ _ _ (spin (principalSheetLog (dot j.1.val x) j.2 / N))
  rewrite [spin.eq_1 (principalSheetLog _ _ / _), principalSheetLog, ← mul_div_assoc, mul_div_cancel₀ _ tatePeriod_ne_zero]
  exact h

variable {ζ η : ℂ} {χ : (ZMod N)ˣ} {d : s.Q → ZMod N}

omit [NeZero N] in
lemma one_mark (hζ : IsPrimitiveRoot ζ N) :
    ζ = ζ ^ (1 : ZMod N).val := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]

private lemma carry {v : AbsoluteValue ℂ ℝ} {a a' : EndpointRoots s c i N}
    (ha : a.Ready v ζ) (ha' : a'.Settled v η)
    (hrise : ∀ j, rise η a'.r j = rise ζ a.r (s.relabel c i χ d j)) :
    a.Good ζ ∧ ∀ j, a'.w j = a.w (s.relabel c i χ d j) := by
  have h : a.Settled v ζ := by
    refine ⟨ha.ne, fun j => ha.branch _ ?_⟩
    obtain ⟨j,rfl⟩ := (s.relabel c i χ d).surjective j
    rw [← hrise]
    exact (ha'.branch j).small
  refine ⟨h.good,fun j => (ha'.branch j).unique ?_⟩
  rw [hrise]
  exact h.branch _

private lemma rise_move (hζ : IsPrimitiveRoot ζ N) (mark : η = ζ ^ (χ : ZMod N).val)
    {r r' : s.Q → ℂ} (hr : ∀ q, r' q = ζ ^ (d q).val * r q)
    (j : s.Sheet c i (ZMod N)) : rise η r' j = rise ζ r (s.relabel c i χ d j) := by
  rw [mark]
  exact congrArg Neg.neg (relabel_mono (A := ℂ) hζ χ d j (v := r) (v' := r') hr)

variable {m : Type} [Fintype m] [DecidableEq m]
variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Equiv.Perm m)

lemma transition_relabel (v : AbsoluteValue ℂ ℝ)
    (hζ : IsPrimitiveRoot ζ N)
    (χ : (ZMod N)ˣ) (d e : s.Q → ZMod N)
    (mark : η = ζ ^ (χ : ZMod N).val)
    (off : ∀ q, q ≠ i → d q = e q)
    {a b a' b' : EndpointRoots s c i N}
    (ha : a.Ready v ζ) (hb : b.Ready v ζ)
    (ha' : a'.Settled v η) (hb' : b'.Settled v η)
    (hra : ∀ q, a'.r q = ζ ^ (d q).val * a.r q)
    (hrb : ∀ q, b'.r q = ζ ^ (e q).val * b.r q) :
    rootTransport D p η a' b' =
      permuteJets D (p (s.twist χ e)) * rootTransport D p ζ a b * (permuteJets D (p (s.twist χ d)))⁻¹ := by
  obtain ⟨ga,wa⟩ := carry ha ha' (rise_move hζ mark hra)
  obtain ⟨gb,wb⟩ := carry hb hb' (rise_move hζ mark hrb)
  exact rootTransport_relabel p D hζ
    ⟨ga,ha'.good,mark,hra,wa⟩ ⟨gb,hb'.good,mark,hrb,wb⟩ off

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end
