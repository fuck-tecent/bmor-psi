import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.IndividualScalarLevel
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.OddSquarefreeMoment
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SpectralCoefficientCompression

section

open scoped BigOperators MatrixGroups Classical
open Matrix

namespace BlomerPascadiResearch

variable {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]

noncomputable def ringShift (c : ℕ) [DecidableEq (RingLine (ZMod c))] (k : ℤ) :=
  ringActionMatrix (ringTranslation (k : ZMod c))

noncomputable def ringBox (c : ℕ) [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))] (H : ℕ) :=
  translationMatrixSum (ringShift c) H

noncomputable def ringSandwich (c : ℕ) [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))] (H : ℕ) :=
  (ringBox c H).conjTranspose * ringActionMatrix (ringInversion (ZMod c)) * (ringBox c H).conjTranspose

omit [NeZero c] [Fintype (RingLine (ZMod c))] in
theorem ring_shift_adjoint (k : ℤ) : (ringShift c k).conjTranspose = ringShift c (-k) := by
  simp only [ringShift, ring_action_adjoint, ring_translation_neg, Int.cast_neg]

omit [NeZero c] in
theorem ring_shift_add (i j : ℤ) : ringShift c i * ringShift c j = ringShift c (i+j) := by
  simp only [ringShift, ring_action_mul, ring_translation_add, Int.cast_add, add_comm]

theorem ring_box_real (H : ℕ) : (ringBox c H).transpose = (ringBox c H).conjTranspose := by
  simp only [ringBox, translationMatrixSum, Matrix.transpose_sum, Matrix.conjTranspose_sum,
    ringShift, ringActionMatrix, Matrix.transpose_permMatrix, Matrix.conjTranspose_permMatrix]

theorem ring_box_recovers {H L : ℕ} (hH : 0 < H) (hphase : 6 * L * (H - 1) ≤ c)
    (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L) (a : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) :
    ∃ b : ℕ → ℂ, (∀ m ∈ s, ‖b m‖ ≤ 2) ∧
      let f := packet s (fun m => (m : ZMod c)) a
      let g := packet s (fun m => (m : ZMod c)) b
      ringBox c H *ᵥ ringLift g = (H : ℂ) • ringLift f ∧
      (ringBox c H).conjTranspose *ᵥ ringLift (fun x => g (-x)) = (H : ℂ) • ringLift (fun x => f (-x)) := by
  obtain ⟨b,hb,hav⟩ := packet_from_short_average hH hphase s hs a ha
  refine ⟨b,hb,?_⟩
  let f := packet s (fun m => (m : ZMod c)) a
  let g := packet s (fun m => (m : ZMod c)) b
  have he (x : ZMod c) : (∑ h ∈ Finset.range H, g (x + h)) = (H : ℂ) * f x := by
    have hnH : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    have hh := hav x
    change f x = (∑ h ∈ Finset.range H, g (x + h)) / (H : ℂ) at hh
    rw [eq_div_iff hnH] at hh
    rw [← hh, mul_comm]
  change ringBox c H *ᵥ ringLift g = (H : ℂ) • ringLift f ∧
    (ringBox c H).conjTranspose *ᵥ ringLift (fun x => g (-x)) = (H : ℂ) • ringLift (fun x => f (-x))
  constructor
  · simp only [ringBox, translationMatrixSum, Matrix.sum_mulVec, ringShift, ring_action_apply]
    funext z
    simp only [Finset.sum_apply, ring_lift_translate, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    by_cases hz : ∃ x, affineRingPoint x = z
    · obtain ⟨x,rfl⟩ := hz
      simpa only [ring_lift_affine, add_comm] using he x
    · simp [ring_lift_outside _ hz]
  · simp only [ringBox, translationMatrixSum, Matrix.conjTranspose_sum, Matrix.sum_mulVec, ringShift, ring_action_adjoint, ring_translation_neg, ring_action_apply]
    funext z
    simp only [Finset.sum_apply, ring_lift_translate, Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Int.cast_neg, neg_add_rev, neg_neg]
    by_cases hz : ∃ x, affineRingPoint x = z
    · obtain ⟨x,rfl⟩ := hz
      simpa only [ring_lift_affine, add_comm] using he (-x)
    · simp [ring_lift_outside _ hz]

theorem ring_bilinear_sandwich {H L : ℕ} (hH : 0 < H) (hphase : 6 * L * (H - 1) ≤ c)
    (s t : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L) (ht : ∀ n ∈ t, n ≤ L)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1) :
    ∃ a' b' : ℕ → ℂ, (∀ m ∈ s, ‖a' m‖ ≤ 2) ∧ (∀ n ∈ t, ‖b' n‖ ≤ 2) ∧
      (H : ℂ) ^ 2 * (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel c m n) =
        ringLift (packet s (fun m => (m : ZMod c)) a') ⬝ᵥ
          (ringSandwich c H *ᵥ ringLift (fun x => packet t (fun n => (n : ZMod c)) b' (-x))) := by
  obtain ⟨a', ha', hf, _⟩ := ring_box_recovers hH hphase s hs a ha
  obtain ⟨b', hb', _, hg⟩ := ring_box_recovers hH hphase t ht b hb
  let A := ringBox c H
  let V := ringActionMatrix (ringInversion (ZMod c))
  let f := ringLift (packet s (fun m => (m : ZMod c)) a)
  let g := ringLift (fun x => packet t (fun n => (n : ZMod c)) b (-x))
  let F := ringLift (packet s (fun m => (m : ZMod c)) a')
  let G := ringLift (fun x => packet t (fun n => (n : ZMod c)) b' (-x))
  change A *ᵥ F = (H : ℂ) • f at hf
  change A.conjTranspose *ᵥ G = (H : ℂ) • g at hg
  refine ⟨a',b',ha',hb',?_⟩
  rw [frozen_all_projective s t a b]
  change (H : ℂ) ^ 2 * (f ⬝ᵥ (V *ᵥ g)) = F ⬝ᵥ ((A.conjTranspose * V * A.conjTranspose) *ᵥ G)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, ← ring_box_real H, Matrix.dotProduct_transpose_mulVec, hf,
    dotProduct_smul, dotProduct_comm (V *ᵥ g) f]
  simp only [smul_eq_mul]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical ComplexConjugate InnerProductSpace MatrixGroups
open Matrix

namespace BlomerPascadiResearch

variable {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))]

noncomputable def affineFrequencyFunctional (m : ZMod c) : Module.Dual ℂ (EuclideanSpace ℂ (RingLine (ZMod c))) where
  toFun v := ∑ x : ZMod c, ZMod.stdAddChar (m*x)*v (affineRingPoint x)
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum,mul_left_comm,smul_eq_mul]

theorem affine_frequency_translation (m t : ZMod c) (v : EuclideanSpace ℂ (RingLine (ZMod c))) :
    affineFrequencyFunctional m (permutationHilbertAction _ _ (ringTranslation t) v) =
      ZMod.stdAddChar (m*t)*affineFrequencyFunctional m v := by
  let B (x : ZMod c) := ZMod.stdAddChar (m*x)*v ((ringTranslation t)⁻¹ • affineRingPoint x)
  change (∑ x,B x)=_
  rw [← Equiv.sum_comp (Equiv.addLeft t) B]
  change (∑ x : ZMod c, ZMod.stdAddChar (m*(t+x))*v ((ringTranslation t)⁻¹ • affineRingPoint (t+x))) = _
  simp only [ring_translation_neg,ring_translation_affine,neg_add_cancel_left,mul_add,AddChar.map_add_eq_mul]
  change _= _*(∑ x : ZMod c, _)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem packet_inner_as_frequencies {I : Type*} (s : Finset I) (f : I → ZMod c) (a : I → ℂ)
    (v : EuclideanSpace ℂ (RingLine (ZMod c))) :
    ⟪WithLp.toLp 2 (ringLift (fun x => packet s f a (-x))),v⟫_ℂ =
      ∑ i ∈ s, conj (a i)*affineFrequencyFunctional (f i) v := by
  change (∑ z : RingLine (ZMod c),v z*conj (ringLift (fun x => packet s f a (-x)) z))=_
  rw [sum_ring_affine _ (fun z hz => by rw [ring_lift_outside _ hz]; simp)]
  simp only [ring_lift_affine,packet,map_sum,map_mul,mul_neg,AddChar.map_neg_eq_conj,Complex.conj_conj,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change _ = conj (a i)*(∑ x : ZMod c, _)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem packet_detects_frequency {I : Type*} (s : Finset I) (f : I → ZMod c) (a : I → ℂ)
    (v : EuclideanSpace ℂ (RingLine (ZMod c)))
    (hv : ⟪v,WithLp.toLp 2 (ringLift (fun x => packet s f a (-x)))⟫_ℂ≠0) :
    ∃ i ∈ s, affineFrequencyFunctional (f i) v≠0 := by
  classical
  by_contra! he
  apply hv
  rw [← inner_conj_symm,packet_inner_as_frequencies]
  simp [Finset.sum_eq_zero (fun i hi => by rw [he i hi,mul_zero] :
    ∀ i ∈ s, conj (a i) * affineFrequencyFunctional (f i) v=0)]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups ComplexOrder
open Matrix

namespace BlomerPascadiResearch

theorem representation_element_matrix {G W X : Type*} [Group G] [Fintype X] [DecidableEq X]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis X ℂ W) (σ : Representation ℂ G W) (k : MonoidAlgebra ℂ G) :
    LinearMap.toMatrix b b (σ.asAlgebraHom k) = MonoidAlgebra.lift ℂ _ G (matrixAction b σ) k := by
  rw [representation_element_sum,matrix_element_sum,map_sum]
  simp only [map_smul,matrix_action_apply]

variable {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]

noncomputable abbrev ringHilbert (c : ℕ) [Fintype (RingLine (ZMod c))] :=
  permutationHilbertAction SL(2,ZMod c) (RingLine (ZMod c))

noncomputable abbrev ringMatrixAction (c : ℕ) [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))] :=
  matrixAction (EuclideanSpace.basisFun (RingLine (ZMod c)) ℂ).toBasis (ringHilbert c)

omit [NeZero c] in
theorem ring_matrix_inverse_action (g : SL(2,ZMod c)) : ringMatrixAction c g = ringActionMatrix g⁻¹ := by
  ext x y
  rw [ringMatrixAction,matrix_action_apply,ringHilbert,permutation_hilbert_matrix]
  change (if g⁻¹ • x=y then (1:ℂ) else 0) =
    ((MulAction.toPermHom SL(2,ZMod c) (RingLine (ZMod c)) g⁻¹).toPEquiv.toMatrix : Matrix _ _ ℂ) x y
  simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]

theorem ring_matrix_star (g : SL(2,ZMod c)) : (ringMatrixAction c g).conjTranspose=ringMatrixAction c g⁻¹ := by
  rw [ring_matrix_inverse_action,ring_action_adjoint,ring_matrix_inverse_action]

def ringShiftElement (c : ℕ) (k : ℤ) : SL(2,ZMod c) := ringTranslation (k:ZMod c)

noncomputable def ringGramElement (c H : ℕ) : MonoidAlgebra ℂ SL(2,ZMod c) :=
  gramElement (ringShiftElement c) (ringInversion (ZMod c)) H

theorem ring_gram_matrix (H : ℕ) : MonoidAlgebra.lift ℂ _ _ (ringMatrixAction c) (ringGramElement c H)=
    (ringSandwich c H).conjTranspose*ringSandwich c H := by
  rw [ringGramElement,matrix_gram_element _ _ _ _ ring_matrix_star]
  have hb : translationMatrixSum (fun t => ringMatrixAction c (ringShiftElement c t)) H = (ringBox c H).conjTranspose := by
    simp only [ringBox,translationMatrixSum,Matrix.conjTranspose_sum,ring_matrix_inverse_action,ringShiftElement,
      ringShift,ring_action_adjoint]
  have hv : ringMatrixAction c (ringInversion (ZMod c))=ringActionMatrix (ringInversion (ZMod c)) := by
    rw [ring_matrix_inverse_action,← ring_action_adjoint,ring_inversion_adjoint]
  simp only [hb,hv,ringSandwich]

theorem ring_gram_evaluation (H : ℕ) :
    (ringHilbert c).asAlgebraHom (ringGramElement c H)=
      ((ringSandwich c H).conjTranspose*ringSandwich c H).toEuclideanLin := by
  let b := (EuclideanSpace.basisFun (RingLine (ZMod c)) ℂ).toBasis
  let F := (ringHilbert c).asAlgebraHom (ringGramElement c H)
  have he : LinearMap.toMatrix b b F=(ringSandwich c H).conjTranspose*ringSandwich c H :=
    (representation_element_matrix b (ringHilbert c) (ringGramElement c H)).trans (ring_gram_matrix H)
  calc
    F = Matrix.toLin b b (LinearMap.toMatrix b b F) := (Matrix.toLin_toMatrix ..).symm
    _ = _ := congrArg (Matrix.toLin b b) he

end BlomerPascadiResearch

end
