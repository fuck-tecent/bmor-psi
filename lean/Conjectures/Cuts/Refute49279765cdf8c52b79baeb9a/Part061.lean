import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part045
import Conjectures.Erdos.ProgressionsPort.G0020
import Conjectures.Erdos.ProgressionsPort.G0046
import Conjectures.Erdos.ProgressionsPort.G0050
import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0057
import Conjectures.Erdos.ProgressionsPort.G0086
import Conjectures.Erdos.ProgressionsPort.G0117
import Conjectures.Erdos.ProgressionsPort.G0122

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3
open Module
open scoped BigOperators TensorProduct

theorem natCast_Icc_eq_translated_Ico {lo hi : ℕ} (hlo : lo ≤ hi) :
    (Finset.Icc lo hi).image (fun n : ℕ => (n : ℤ)) =
      Finset.Ico (lo : ℤ) ((lo : ℤ) + (Finset.Icc lo hi).card) := by
  have hlen : (((Finset.Icc lo hi).card : ℕ) : ℤ) = (hi : ℤ) + 1 - (lo : ℤ) := by
    rw [Nat.card_Icc, Int.natCast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ext x
  rw [Finset.mem_image, Finset.mem_Ico, hlen]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have := Finset.mem_Icc.mp hn
    omega
  · intro hx
    refine ⟨x.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.toNat_of_nonneg ?_⟩ <;> omega

theorem exists_intrinsic_typeI_dilation_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {n : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s n) (ω : Fin n → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (p : ℝ), 1 ≤ p →
      ∀ (T : D.Niltest (fun _ : Unit => 1)), T.ComplexityLE p →
      ∀ (η : L →ₗ[ℚ] ℚ), (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        T.observable (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * T.observable x) →
      ∀ (d Q b lo hi : ℕ), 0 < Q → lo ≤ hi →
      Real.exp ((p + C) ^ C) ≤ ((Finset.Icc lo hi).card : ℝ) →
      Real.exp (-p) ≤
        ‖∑ x ∈ Finset.Icc lo hi, T.eval (fun _ => ((d * (Q * x + b) : ℕ) : ℤ))‖ /
          ((Finset.Icc lo hi).card : ℝ) →
      ∀ (H q r : ℝ), 0 < H → 0 ≤ q → 0 ≤ r → (Q : ℝ) ≤ Real.exp r →
      Real.exp (-q) * (H / (Q : ℝ)) ≤ ((Finset.Icc lo hi).card : ℝ) →
      D.filtration.ControlledSymbolFactorization D.basis ω hF η (fun _ => H)
        ((T.scalarAffinePullback (d : ℚ) (fun _ => 0)).symbol D.basis ω hF)
        ((p + C) ^ C + (s : ℝ) * (q + r)) := by
  obtain ⟨C, hC, hstep⟩ := exists_translated_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro L _ _ n _ _ _ _ D ω hF p hp T hT η hη hvertical d Q b lo hi hQ hlo hlong
    hmean H q r hH hq hr hQexp hphysical
  let S := Finset.Icc lo hi
  let len := S.card
  let Td := T.scalarAffinePullback (d : ℚ) (fun _ => 0)
  let V := Td.scalarAffinePullback (Q : ℚ) (fun _ => (b : ℚ))
  have hlen : 0 < len := Finset.card_pos.mpr ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩⟩
  have heval (x : ℕ) :
      V.eval (fun _ => (x : ℤ)) = T.eval (fun _ => ((d * (Q * x + b) : ℕ) : ℤ)) := by
    have houter := Td.scalarAffinePullback_eval_integer (Q : ℤ) (fun _ => (b : ℤ))
      (fun _ => (x : ℤ))
    have hinner := T.scalarAffinePullback_eval_integer (d : ℤ) (fun _ => (0 : ℤ))
      (fun _ => (Q : ℤ) * x + b)
    exact (by simpa only [V, Int.cast_natCast] using houter :
        V.eval (fun _ => (x : ℤ)) = Td.eval (fun _ => (Q : ℤ) * x + b)).trans
      (by simpa only [Td, Int.cast_natCast, Int.cast_zero, Nat.cast_mul, Nat.cast_add, add_zero]
        using hinner)
  have hcast : Function.Injective (fun x : ℕ => (x : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have hbias : Real.exp (-p) ≤
      ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (lo : ℤ)) (fun _ => len), V.eval x‖ := by
    rw [unitIntervalBox_expect, ← natCast_Icc_eq_translated_Ico hlo, Finset.expect_image hcast.injOn]
    simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, heval]
    exact hmean
  have hcontrolled := hstep D ω hF p (zero_le_one.trans hp)
    (by simpa only [Fintype.card_unit, Nat.cast_one] using hp) V hT η hη hvertical
    (fun _ => (lo : ℤ)) (fun _ => len) (fun _ => hlen) (fun _ => hlong) hbias
  obtain ⟨m, W, v, hm, hmexp, hv, hW, hheight, hηW, hIn⟩ :=
    hcontrolled.exists_in D.filtration D.basis ω hF
  have htransport := Td.scalarAffineCell_factorization_to_original D.basis ω hF Q hQ
    (fun _ => (b : ℚ)) hIn (fun _ => by exact_mod_cast hlen) (fun _ => hH) hq
    (fun _ => hphysical)
  let B := (p + C) ^ C + (s : ℝ) * (q + r)
  have hb : (p + C) ^ C + (s : ℝ) * q ≤ B := by
    dsimp only [B]
    gcongr
    exact le_add_of_nonneg_right hr
  obtain ⟨E, P, R, hprod, hE, hR, hP⟩ :=
    htransport.mono D.filtration D.basis ω hF hb (fun _ => hH)
  have hQpow : (Q : ℝ) ^ s ≤ Real.exp ((s : ℝ) * (q + r)) := by
    calc
      _ ≤ Real.exp r ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hQexp s
      _ = Real.exp ((s : ℝ) * r) := (Real.exp_nat_mul r s).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq) (Nat.cast_nonneg s))
  have hm' : ((m * Q ^ s : ℕ) : ℝ) ≤ Real.exp B := by
    rw [Nat.cast_mul, Nat.cast_pow, show Real.exp B =
      Real.exp ((p + C) ^ C) * Real.exp ((s : ℝ) * (q + r)) from Real.exp_add _ _]
    exact mul_le_mul hmexp hQpow (by positivity) (Real.exp_nonneg _)
  have hbase : (p + C) ^ C ≤ B :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s) (add_nonneg hq hr))
  exact ⟨m * Q ^ s, E, P, R, W, v, Nat.mul_pos hm (pow_pos hQ _), hm', hprod,
    hE, hR, hv, hW, fun i j => (hheight i j).trans hbase, hηW, hP⟩

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3
open Module RationalFilteredNilmanifold
open scoped BigOperators TensorProduct

theorem exists_intrinsic_typeII_dilation_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {n : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s n) (p : ℝ), 2 ≤ p →
      ∀ (T : D.Niltest (fun _ : Unit => 1)), T.ComplexityLE p →
      ∀ (η : L →ₗ[ℚ] ℚ), (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        T.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            T.observable x) →
      ∀ (d e Q r lo hi : ℕ), 0 < Q → lo ≤ hi →
      Real.exp ((p + C) ^ C) ≤ ((Finset.Icc lo hi).card : ℝ) →
      Real.exp (-p) ≤ ‖∑ x ∈ Finset.Icc lo hi,
        T.eval (fun _ => ((d * (Q * x + r) : ℕ) : ℤ)) *
          star (T.eval (fun _ => ((e * (Q * x + r) : ℕ) : ℤ)))‖ / ((Finset.Icc lo hi).card : ℝ) →
      ∀ (H a b : ℝ), 0 < H → 0 ≤ a → 0 ≤ b → (Q : ℝ) ≤ Real.exp b →
      Real.exp (-a) * (H / (Q : ℝ)) ≤ ((Finset.Icc lo hi).card : ℝ) →
      let V := T.scalarAffinePullback (d : ℚ) (fun _ => 0)
      let W := (T.scalarAffinePullback (e : ℚ) (fun _ => 0)).conjugate
      ∃ (basis : Basis (Fin (finrank ℚ (PairAlgebra L L))) ℚ (PairAlgebra L L))
        (ω : Fin (finrank ℚ (PairAlgebra L L)) → ℕ)
        (hF : ∀ k, (pi (pairModels D D)).filtration.layer k =
          Submodule.span ℚ (basis '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D D)).basis.repr (basis i) j) ≤ (p + C) ^ C) ∧
        (pi (pairModels D D)).filtration.ControlledSymbolFactorization basis ω hF
          (pairFrequency η (-η)) (fun _ => H) (pairOrbitSymbol D D V.orbit W.orbit basis ω hF)
          ((p + C) ^ C + (s : ℝ) * (a + b)) := by
  obtain ⟨C, hC, hstep⟩ := exists_intrinsic_pair_affine_cell_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro L _ _ n _ _ _ _ D p hp T hT η hη hvertical d e Q r lo hi hQ hlo hlong hmean H a b hH ha hb
    hQexp hphysical V W
  let len := (Finset.Icc lo hi).card
  have hp₁ : 1 ≤ p := (by norm_num : (1 : ℝ) ≤ 2).trans hp
  have hσ : (Fintype.card Unit : ℝ) ≤ p := by
    simpa only [Fintype.card_unit, Nat.cast_one] using hp₁
  have hlen : 0 < len := Finset.card_pos.mpr ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩⟩
  have hθ (i : Fin n) : rationalLogHeight ((-η) (D.basis i)) ≤ p := by
    simpa [rationalLogHeight] using hη i
  have hvertW : ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
      W.observable (z • x) = CircleFourier.character
        ((realifyFunctional (-η) z.coord : ℝ) : CircleFourier.Circle) * W.observable x :=
    (T.scalarAffinePullback (e : ℚ) (fun _ => 0)).conjugate_vertical η hvertical
  have heval (f x : ℕ) :
      (T.scalarAffinePullback (f : ℚ) (fun _ => 0)).eval (fun _ => (Q : ℤ) * x + r) =
        T.eval (fun _ => ((f * (Q * x + r) : ℕ) : ℤ)) := by
    simpa only [Int.cast_natCast, Int.cast_zero, Nat.cast_add, Nat.cast_mul, add_zero] using
      T.scalarAffinePullback_eval_integer (f : ℤ) (fun _ => 0) (fun _ => (Q : ℤ) * x + r)
  have hcast : Function.Injective (fun x : ℕ => (x : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have hbias : Real.exp (-p) ≤
      ‖𝔼 x ∈ translatedIntegerBox (fun _ : Unit => (lo : ℤ)) (fun _ => len),
        V.eval (fun i => (Q : ℤ) * x i + r) * W.eval (fun i => (Q : ℤ) * x i + r)‖ := by
    rw [unitIntervalBox_expect, ← natCast_Icc_eq_translated_Ico hlo, Finset.expect_image hcast.injOn]
    simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
      V, W, Niltest.eval_conjugate, heval]
    exact hmean
  exact hstep D D V W hp ha hb hT hT Q hQ hQexp (fun _ => (r : ℤ)) η (-η)
    hη hθ hvertical hvertW (fun _ => (lo : ℤ)) (fun _ => len) (fun _ => H)
    (fun _ => hlen) (fun _ => hH) hσ (fun _ => hlong) (fun _ => hphysical) hbias

end PrimeUniformity

end

section
namespace PrimeUniformity

open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration RationalFilteredNilmanifold

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s n : ℕ}
  (D : RationalFilteredNilmanifold L s n)

def intrinsicTypeIIAxisLieHom : L →ₗ⁅ℚ⁆ PairAlgebra L L :=
  liePiSingle (M := BoolLieFamily L L) true

@[simp] theorem intrinsicTypeIIAxisLieHom_true (x : L) : intrinsicTypeIIAxisLieHom x true = x := rfl

@[simp] theorem intrinsicTypeIIAxisLieHom_false (x : L) : intrinsicTypeIIAxisLieHom x false = 0 := rfl

set_option maxHeartbeats 350000 in
theorem intrinsicTypeIIAxisLieHom_mem_layer (d : ℕ) (x : L) (hx : x ∈ D.filtration.layer d) :
    intrinsicTypeIIAxisLieHom x ∈ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).layer d := by
  change intrinsicTypeIIAxisLieHom x ∈
    (NilpotentLieFiltration.pi (fun i => (pairModels D D i).filtration)).layer d
  rw [NilpotentLieFiltration.mem_pi_layer]
  intro i
  cases i
  · change intrinsicTypeIIAxisLieHom x false ∈ D.filtration.layer d
    rw [intrinsicTypeIIAxisLieHom_false]
    exact Submodule.zero_mem _
  · change intrinsicTypeIIAxisLieHom x true ∈ D.filtration.layer d
    rwa [intrinsicTypeIIAxisLieHom_true]

noncomputable def intrinsicTypeIIAxisFast (W : LieSubalgebra ℚ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).AssociatedGraded) :
    LieSubalgebra ℚ D.filtration.AssociatedGraded :=
  W.comap (D.filtration.associatedGradedMap (NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i))) intrinsicTypeIIAxisLieHom
    (intrinsicTypeIIAxisLieHom_mem_layer D))

set_option maxHeartbeats 350000 in
theorem intrinsicTypeIIAxisFast_mem_layer_iff (W : LieSubalgebra ℚ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).AssociatedGraded)
    (d : ℕ) (x : D.filtration.layer d) :
    (x : L) ∈ D.filtration.gradedRefiltrationLayer (intrinsicTypeIIAxisFast D W) d ↔
      intrinsicTypeIIAxisLieHom (x : L) ∈ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).gradedRefiltrationLayer W d := by
  rw [D.filtration.mem_gradedRefiltrationLayer_iff (intrinsicTypeIIAxisFast D W) d x]
  rw [((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).mem_gradedRefiltrationLayer_iff W d
    ⟨intrinsicTypeIIAxisLieHom (x : L), intrinsicTypeIIAxisLieHom_mem_layer D d x x.property⟩]
  change D.filtration.associatedGradedMap (NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i))) intrinsicTypeIIAxisLieHom
    (intrinsicTypeIIAxisLieHom_mem_layer D) (D.filtration.associatedGradedPieceMap d x) ∈ W ↔ _
  rw [D.filtration.associatedGradedMap_piece]

set_option maxHeartbeats 350000 in
theorem intrinsicTypeIIAxisFast_top_zero (W : LieSubalgebra ℚ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).AssociatedGraded)
    (η : L →ₗ[ℚ] ℚ)
    (hzero : ∀ z ∈ ((NilpotentLieFiltration.pi (fun i => RationalFilteredNilmanifold.filtration (pairModels D D i)))).gradedRefiltrationLayer W s, pairFrequency η (-η) z = 0) :
    ∀ x ∈ D.filtration.gradedRefiltrationLayer (intrinsicTypeIIAxisFast D W) s, η x = 0 := by
  intro x hx
  have hxs := D.filtration.gradedRefiltrationLayer_le (intrinsicTypeIIAxisFast D W) s hx
  have hy := (intrinsicTypeIIAxisFast_mem_layer_iff D W s ⟨x, hxs⟩).mp hx
  have h : η x + (-η) (0 : L) = 0 :=
    (pairFrequency_apply η (-η) (intrinsicTypeIIAxisLieHom x)).symm.trans (hzero _ hy)
  rwa [map_zero, add_zero] at h

variable {ι κ : Type*} (e : Basis ι ℚ L) (b : Basis κ ℚ (PairAlgebra L L))

set_option maxHeartbeats 350000 in
theorem intrinsicTypeIIAxisLieHom_basisChange_logHeight [Fintype ι] [Fintype κ]
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hpair : (RationalFilteredNilmanifold.pi (pairModels D D)).GeometryComplexityLE p)
    (heH : ∀ i j, rationalLogHeight (D.basis.repr (e i) j) ≤ p)
    (hbH : ∀ i j, rationalLogHeight ((RationalFilteredNilmanifold.pi (pairModels D D)).basis.repr (b i) j) ≤ p) :
    ∀ i j, rationalLogHeight (b.repr (intrinsicTypeIIAxisLieHom (e i)) j) ≤
      adaptedMarkedMapHeightBudget p := by
  apply markedMap_basisChange_logHeight D (RationalFilteredNilmanifold.pi (pairModels D D)) e b
    intrinsicTypeIIAxisLieHom.toLinearMap hp hD hpair heH hbH
  intro i j
  exact rationalLogHeight_le_of_height (productInclusion_matrix_height (pairModels D D) true i j)
    (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hp)

set_option maxHeartbeats 350000 in
theorem projected_axis_row_kernel
    {V P Q X : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup P] [Module ℚ P]
    [AddCommGroup Q] [Module ℚ Q] [AddCommGroup X] [Module ℚ X]
    (fast : Submodule ℚ V) (quotient : V →ₗ[ℚ] P) (axis : X →ₗ[ℚ] V)
    (rows : P →ₗ[ℚ] Q) (hrows : LinearMap.ker rows = fast.map quotient) :
    LinearMap.ker ((rows.comp quotient).comp axis) =
      (fast ⊔ LinearMap.ker quotient).comap axis := by
  rw [LinearMap.ker_comp, LinearMap.ker_comp, hrows, Submodule.comap_map_eq]

end PrimeUniformity

end
