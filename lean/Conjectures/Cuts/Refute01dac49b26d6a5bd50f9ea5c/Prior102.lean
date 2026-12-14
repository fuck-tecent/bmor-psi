import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior098

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)

variable (p : ℕ) [Fact p.Prime]

abbrev Qpbar := PadicAlgCl p

section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)

scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y

end IntermediateField

scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩

scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F

end IntermediateField

section Padic

variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]

scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]

include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance

theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x

section Zp

variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]

theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl

scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]

scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L

end Zp

scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)

end Padic

section Inclusion

variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}

abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }

theorem coe_inclusionAlgebra (h : E ≤ F) (x : E) :
    letI := inclusionAlgebra h
    (algebraMap E F x : L) = x := rfl

theorem inclusionAlgebra_tower (h : E ≤ F) :
    letI := inclusionAlgebra h
    IsScalarTower E F L :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Inclusion

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop

theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le

theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit

theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩

theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm

theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall

instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe

instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)

section Proper

open scoped NormedField

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2

instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1

instance : Finite (res F) := (proper_arithmetic F).2

end Proper

section Algebras
variable [NormedAlgebra K L]

theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']

instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)

@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl

@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl

theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)

instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩

instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)

instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y

instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

theorem algebraMap_integers_apply {A : Type*} [Semiring A] [Algebra K A]
    (x : integers K) : algebraMap (integers K) A x = algebraMap K A x := rfl

theorem smul_integers_apply {A : Type*} [SMul K A] (x : integers K) (y : A) :
    x • y = (x : K) • y := rfl

variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]

instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)

instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))

end Algebras

section Padic

variable [NormedAlgebra ℚ_[p] K]

def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]

@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl

@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl

instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom

theorem algebraMap_zp_integers (x : ℤ_[p]) :
    algebraMap ℤ_[p] (integers K) x =
      algebraMap (integers ℚ_[p]) (integers K) (equivZp p x) := rfl

@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl

@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl

theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])

instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩

instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)

instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))

instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))

def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField

@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero

variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K

variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K

variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)

variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K

instance : CharP (res ℚ_[p]) p := charP_res p _
instance : CharP (res (Qpbar p)) p := charP_res p _
instance : CharP (res ℂ_[p]) p := charP_res p _
instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _

end Padic

theorem cp_norm_eq_valuation (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
  exact congrArg (fun y : NNReal => (y : ℝ)) (Valuation.embedding_restrict (PadicComplex.valued p).v x)

theorem integers_cp : integers ℂ_[p] = 𝓞_ℂ_[p] := by
  ext x
  rw [mem_integers, cp_norm_eq_valuation]
  rfl

def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)

@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl

instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)

theorem mapInt_isometry (f : K →+* L) (hf : Isometry f) :
    Isometry (mapInt f hf) :=
  fun _ _ => hf _ _

def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)

@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl

@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id

theorem mapRes_comp (f : K →+* L) (hf : Isometry f) (g : L →+* M) (hg : Isometry g) :
    mapRes (g.comp f) (hg.comp hf) = (mapRes g hg).comp (mapRes f hf) :=
  ResidueField.map_comp (mapInt f hf) (mapInt g hg)

section
variable (K L) [NormedAlgebra K L]

theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl

theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]

end

scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul

open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Action
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

abbrev GQp := Gal(Qpbar p/ℚ_[p])

section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]

theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)

theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]

theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)

scoped instance [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩

end Spectral

section Completion
open UniformSpace Completion

theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)

variable (G X : Type*)

scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Completion X) :=
  ⟨fun g => (isometry_smul X g).completion_map⟩

scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [ContinuousSMul G X] : ContinuousSMul G (Completion X) := by
  refine continuousSMul_of_denseRange denseRange_coe fun x => ?_
  let : UniformContinuousConstSMul G X :=
    ⟨fun g => (isometry_smul X g).uniformContinuous⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id'.smul continuous_const)

scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
    [UniformContinuousConstSMul G X] :
    MulSemiringAction G (Completion X) where
  smul_one g := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul g x y := by
    refine induction_on₂ x y ?_ (fun x y => ?_)
    · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    rw [← coe_mul, ← coe_smul, smul_mul', coe_mul, coe_smul, coe_smul]

end Completion

section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

scoped instance : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun g => (isometry_smul L g).uniformContinuous⟩

scoped instance : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))

theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x

end

variable {p}

@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x

theorem norm_smul_cp (g : GQp p) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ :=
  (isometry_smul ℂ_[p] g).norm_map_of_map_zero (smul_zero g) x

@[simp]
theorem coe_gqp_apply (g : GQp p) (x : Qpbar p) :
    (g x : ℂ_[p]) = g • (x : ℂ_[p]) :=
  UniformSpace.Completion.coe_smul g x

@[simp]
theorem algebraMap_gqp_apply (g : GQp p) (x : Qpbar p) :
    algebraMap (Qpbar p) ℂ_[p] (g x) = g • algebraMap (Qpbar p) ℂ_[p] x :=
  coe_gqp_apply ..

scoped instance {G X : Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun g => isometry_smul X (g : G)⟩

section Integers

variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]

scoped instance : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)

theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl

scoped instance : IsIsometricSMul G (integers K) :=
  ⟨fun g x y => isometry_smul K g x.val y.val⟩

scoped instance [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)

scoped instance {R : Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
    [SMulCommClass G R K] : SMulCommClass G (integers R) (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩

scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
    SMulCommClass G ℤ_[p] (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g (r : ℚ_[p]) x.val)⟩

theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh

end Integers

variable (p) in

def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker

theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl

instance : (inertia p).Normal := by unfold inertia; infer_instance

def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1

variable {g h : GQp p} {q r : ℕ}

theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩

@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]

theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp

theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x

variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1

namespace IsGeoFrob

theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x

theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm

theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]

theorem pow (hg : IsGeoFrob g q) (n : ℕ) :
    IsGeoFrob (g ^ n) (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg

theorem conj (hg : IsGeoFrob g q) (h : GQp p) :
    IsGeoFrob (h * g * h⁻¹) q :=
  isGeoFrob_iff_res.mpr fun x => by
    rw [mul_smul, mul_smul, ← smul_pow', hg.res_eq, smul_inv_smul]

theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]

theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)

end IsGeoFrob

section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))

def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }

theorem coe_completed :
    (completed F : Set ℂ_[p]) = closure (Set.range (algebraMap F ℂ_[p])) := rfl

theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)

theorem isClosed_completed : IsClosed (completed F : Set ℂ_[p]) := by
  rw [coe_completed]
  exact isClosed_closure

instance : CompleteSpace (completed F) :=
  letI := isClosed_completed F
  IsClosed.completeSpace_coe

scoped instance : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1

scoped instance : IsScalarTower F (completed F) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl

theorem denseRange_completed : DenseRange (algebraMap F (completed F)) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.prop

end Completed

section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]

scoped instance : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield

theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl

scoped instance [IsIsometricSMul (GQp p) L] : IsIsometricSMul (GQp p) F :=
  ⟨fun g x y => isometry_smul L g x.1 y.1⟩

scoped instance [ContinuousSMul (GQp p) L] : ContinuousSMul (GQp p) F :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := F) continuous_id (fun {_ _} => rfl)

scoped instance [SMulCommClass (GQp p) ℚ_[p] L] : SMulCommClass (GQp p) ℚ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩

scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [SMulCommClass (GQp p) ℤ_[p] L] : SMulCommClass (GQp p) ℤ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩

end Action

section
variable (F : IntermediateField ℚ_[p] (Qpbar p))

scoped instance [Normal ℚ_[p] F] : IsInvariantSubfield (GQp p) F.toSubfield where
  smul_mem g x hx := by
    change g (algebraMap F (Qpbar p) ⟨x, hx⟩) ∈ F
    rw [← AlgEquiv.restrictNormal_commutes]
    exact Subtype.property _

variable [IsInvariantSubfield (GQp p) F.toSubfield]

theorem algebraMap_cp_smul (x : F) (g : GQp p) :
    algebraMap F ℂ_[p] (g • x) = g • algebraMap F ℂ_[p] x :=
  algebraMap_gqp_apply g x

scoped instance : IsInvariantSubfield (GQp p) (completed F).toSubfield where
  smul_mem g := by
    have h : Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
      by rintro _ ⟨x, rfl⟩; exact ⟨g • x, algebraMap_cp_smul F x g⟩
    exact h.closure (continuous_const_smul g)

theorem algebraMap_completed_smul (x : F) (g : GQp p) :
    algebraMap F (completed F) (g • x) = g • algebraMap F (completed F) x :=
  Subtype.ext (algebraMap_cp_smul F x g)

end

open IntermediateField

variable (p)

def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)

theorem mem_unram {x : Qpbar p} :
    x ∈ unram p ↔ ∀ g ∈ inertia p, g x = x :=
  mem_fixedField_iff ..

@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩

instance : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)

abbrev completedUnram := completed (unram p)

theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]

def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)

theorem continuous_cyc : Continuous (cyc p) :=
  cyclotomicCharacter.continuous ..

variable {p} in
theorem cyc_spec (g : GQp p) {n : ℕ} {x : Qpbar p} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cyc p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx

variable {p} in
theorem cyc_cp (g : GQp p) :
    cyc p g = cyclotomicCharacter ℂ_[p] p (MulSemiringAction.toRingAut _ _ g) :=
  cyclotomicCharacter_eq p (algebraMap (Qpbar p) ℂ_[p]) (MulSemiringAction.toRingAut _ _ g)
    _ (algebraMap_gqp_apply g)

variable {p} in
theorem cyc_spec_cp (g : GQp p) {n : ℕ} {x : ℂ_[p]} (hx : x ^ p ^ n = 1) :
    g • x = x ^ (PadicInt.toZModPow n (cyc p g).val).val := by
  rw [cyc_cp]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Defs
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

section
variable (ι : qbar →+* Qpbar p)

def resQ : GQp p →* GQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom qbar).comp (AlgEquiv.restrictScalarsHom ℚ)

@[simp]
theorem resQ_apply (g : GQp p) (x : qbar) : ι (resQ ι g x) = g (ι x) :=
  letI := ι.toAlgebra
  AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) qbar x

theorem comp_resQ (g : GQp p) :
    ι.comp (resQ ι g).toRingHom = g.toRingHom.comp ι :=
  RingHom.ext (resQ_apply ι g)

theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]

theorem resQ_pre (σ : GQ) (g : GQp p) :
    resQ (ι.comp σ.toRingHom) g = σ⁻¹ * resQ ι g * σ := by
  apply AlgEquiv.ext
  intro x
  apply (ι.comp σ.toRingHom).injective
  rw [resQ_apply]
  change g (ι (σ x)) = ι (σ (σ.symm (resQ ι g (σ x))))
  rw [σ.apply_symm_apply, resQ_apply]

theorem resQ_post (g h : GQp p) :
    resQ (g.toRingHom.comp ι) h = resQ ι (g⁻¹ * h * g) := by
  rw [← comp_resQ, resQ_pre, map_mul, map_mul, map_inv]

theorem exists_gq_comp (ι' : qbar →+* Qpbar p) :
    ∃ σ : GQ, ι.comp σ.toRingHom = ι' :=
  letI := ι.toAlgebra
  ⟨ι'.toRatAlgHom.restrictNormal' qbar,
    RingHom.ext (ι'.toRatAlgHom.restrictNormal_commutes qbar)⟩

scoped instance : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

variable (p)

def cycQ : GQ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter qbar p).comp (MulSemiringAction.toRingAut _ _)

theorem continuous_cycQ : Continuous (cycQ p) :=
  cyclotomicCharacter.continuous ..

theorem cycQ_spec (g : GQ) {n : ℕ} {x : qbar} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycQ p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx

variable {p}

@[simp]
theorem cycQ_resQ (g : GQp p) : cycQ p (resQ ι g) = cyc p g :=
  cyclotomicCharacter_eq p ι (MulSemiringAction.toRingAut _ _ (resQ ι g))
    (MulSemiringAction.toRingAut _ _ g) (resQ_apply ι g)

end

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

def localField : IntermediateField ℚ_[p] (Qpbar p) :=
  adjoin ℚ_[p] (ι '' qPart K)

def localGal : Subgroup (GQp p) :=
  (GK K).comap (resQ ι)

def localInertia : Subgroup (GQp p) :=
  inertia p ⊓ localGal K ι

theorem mem_localGal {g : GQp p} :
    g ∈ localGal K ι ↔ resQ ι g ∈ GK K := Iff.rfl

@[simp]
theorem mem_localInertia {g : GQp p} :
    g ∈ localInertia K ι ↔ g ∈ inertia p ∧ g ∈ localGal K ι := Iff.rfl

def resK : localGal K ι →* GK K :=
  ((resQ ι).comp (localGal K ι).subtype).codRestrict (GK K) fun g => g.prop

@[simp]
theorem coe_resK (g : localGal K ι) : (resK K ι g : GQ) = resQ ι g := rfl

theorem continuous_resK : Continuous (resK K ι) :=
  ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _

theorem isClosed_localGal : IsClosed (localGal K ι : Set (GQp p)) :=
  (isClosed_GK K).preimage (continuous_resQ ι)

instance : CompactSpace (localGal K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localGal K ι).isCompact

theorem isClosed_localInertia : IsClosed (localInertia K ι : Set (GQp p)) :=
  (isClosed_inertia p).inter (isClosed_localGal K ι)

instance : CompactSpace (localInertia K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localInertia K ι).isCompact

theorem localGal_antitone : Antitone (localGal · ι) :=
  fun _ _ h _ hg => GK_antitone h hg

theorem localInertia_antitone : Antitone (localInertia · ι) :=
  fun _ _ h => inf_le_inf le_rfl (localGal_antitone ι h)

theorem emb_mem_localField (x : qbar) (hx : (x : ℂ) ∈ K) :
    ι x ∈ localField K ι :=
  subset_adjoin _ _ ⟨x, hx, rfl⟩

theorem localField_le {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x : qbar, (x : ℂ) ∈ K → ι x ∈ F := by
  rw [localField, adjoin_le_iff, Set.image_subset_iff]
  rfl

theorem localField_monotone : Monotone (localField · ι) :=
  fun _ _ h => (localField_le _ _).mpr fun x hx => emb_mem_localField _ _ x (h hx)

@[simp]
theorem fixingSubgroup_localField : (localField K ι).fixingSubgroup = localGal K ι := by
  apply le_antisymm
  · intro g hg
    refine (mem_localGal K ι).mpr ((mem_GK K).mpr fun x hx => ι.injective ?_)
    rw [resQ_apply]
    exact ((localField K ι).mem_fixingSubgroup_iff _).mp hg _ (emb_mem_localField K ι x hx)
  · rw [← IntermediateField.le_iff_le, localField_le]
    refine fun x hx => (mem_fixedField_iff ..).mpr fun g hg => ?_
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal K ι).mp hg) x hx]

@[simp]
theorem fixedField_localGal : fixedField (localGal K ι) = localField K ι := by
  rw [← fixingSubgroup_localField, InfiniteGalois.fixedField_fixingSubgroup]

theorem mem_localField {x : Qpbar p} :
    x ∈ localField K ι ↔ ∀ g ∈ localGal K ι, g x = x := by
  rw [← fixedField_localGal, mem_fixedField_iff]

theorem localField_eq_bot :
    localField K ι = ⊥ ↔ localGal K ι = ⊤ := by
  constructor
  · intro h; rw [← fixingSubgroup_localField, h, fixingSubgroup_bot]
  · intro h
    rw [← fixedField_localGal, h, ← fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]

@[simp]
theorem localGal_bot : localGal ⊥ ι = ⊤ := by simp [localGal]

@[simp]
theorem localField_bot : localField ⊥ ι = ⊥ := by simp [localField_eq_bot]

section Normal
variable [(GK K).Normal]

instance : (localGal K ι).Normal := by unfold localGal; infer_instance

instance : (localInertia K ι).Normal := by unfold localInertia; infer_instance

instance : IsGalois ℚ_[p] (localField K ι) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_localField]; infer_instance)

end Normal

section Finite
variable [NumberField K]

theorem isOpen_localGal : IsOpen (localGal K ι : Set (GQp p)) :=
  (isOpen_GK K).preimage (continuous_resQ ι)

instance : FiniteDimensional ℚ_[p] (localField K ι) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_localField]; exact isOpen_localGal K ι)

omit [NumberField K] in
theorem index_localGal :
    (localGal K ι).index = Module.finrank ℚ_[p] (localField K ι) := by
  rw [← fixingSubgroup_localField, finrank_eq_fixingSubgroup_index]

theorem finrank_localField_le :
    Module.finrank ℚ_[p] (localField K ι) ≤ Module.finrank ℚ K := by
  rw [← index_localGal, ← index_GK, localGal, Subgroup.index_comap,
    ← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)

instance : (localGal K ι).FiniteIndex :=
  ⟨by rw [index_localGal]; exact Module.finrank_pos.ne'⟩

def emb (ι : qbar →+* Qpbar p) : K →+* Qpbar p :=
  ι.comp (inclQbar K).toRingHom

@[simp]
theorem emb_apply (x : K) : emb K ι x = ι (inclQbar K x) := rfl

def toLocal (ι : qbar →+* Qpbar p) : K →+* localField K ι :=
  (emb K ι).codRestrict _ fun x => emb_mem_localField K ι _ x.prop

@[simp]
theorem coe_toLocal (x : K) :
    (toLocal K ι x : Qpbar p) = ι (inclQbar K x) := rfl

theorem localField_le_emb {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x, emb K ι x ∈ F := by
  rw [localField_le]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩

theorem localField_adjoin : localField K ι = adjoin ℚ_[p] (Set.range (emb K ι)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [localField_le_emb, adjoin_le_iff, Set.range_subset_iff]
    rfl

end Finite

theorem isClosed_localField : IsClosed (localField K ι : Set (Qpbar p)) := by
  have : (localField K ι : Set (Qpbar p)) = ⋂ g ∈ localGal K ι, {x | g x = x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred, SetLike.mem_coe, mem_localField]
  rw [this]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id

theorem localField_eq_closure :
    (localField K ι : Set (Qpbar p)) = closure (ι '' qPart K) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (subset_adjoin _ _) (isClosed_localField K ι))
  let S := (qPart K).toSubfield.map ι
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] (Qpbar p) x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    exact S.le_topologicalClosure ⟨algebraMap ℚ qbar r, (qPart K).algebraMap_mem r, by simp⟩
  let T : IntermediateField ℚ_[p] (Qpbar p) :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  change localField K ι ≤ T
  exact adjoin_le_iff.mpr S.le_topologicalClosure

section
variable [NumberField K]

theorem localField_eq_closure_emb :
    (localField K ι : Set (Qpbar p)) = closure (Set.range (emb K ι)) := by
  rw [localField_eq_closure]
  congr 1
  exact Set.ext fun _ =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact ⟨_, x.prop, rfl⟩⟩

theorem denseRange_toLocal : DenseRange (toLocal K ι) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  change (x : Qpbar p) ∈ closure (Set.range (emb K ι))
  rw [← localField_eq_closure_emb]
  exact x.prop

variable (p) in
theorem emb_surjective : Function.Surjective (emb K (p := p)) := by
  intro f
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let j : qbar →ₐ[K] Qpbar p := IsAlgClosed.lift
  refine ⟨j.toRingHom, ?_⟩
  apply RingHom.ext
  exact j.commutes

variable [NumberField L]

theorem localGal_sup : localGal (K ⊔ L) ι = localGal K ι ⊓ localGal L ι := by
  simp only [localGal, GK_sup, Subgroup.comap_inf]

theorem localField_sup : localField (K ⊔ L) ι = localField K ι ⊔ localField L ι := by
  rw [← fixedField_localGal, localGal_sup, ← fixingSubgroup_localField, ← fixingSubgroup_localField,
    ← fixingSubgroup_sup, InfiniteGalois.fixedField_fixingSubgroup]

end

abbrev localResCard (F : IntermediateField ℚ_[p] (Qpbar p)) : ℕ :=
  Nat.card (res F)

def resCard : ℕ :=
  localResCard (localField K ι)

def resDeg : ℕ :=
  Nat.log p (resCard K ι)

section Finite
variable [NumberField K]

theorem resCard_eq_pow_finrank :
    resCard K ι = p ^ Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resCard, localResCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]

theorem resDeg_eq_finrank :
    resDeg K ι = Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resDeg, resCard_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem resCard_eq_pow :
    resCard K ι = p ^ resDeg K ι := by rw [resDeg_eq_finrank, resCard_eq_pow_finrank]

theorem resDeg_pos : 0 < resDeg K ι := by
  rw [resDeg_eq_finrank]
  exact Module.finrank_pos

theorem one_lt_resCard : 1 < resCard K ι :=
  Finite.one_lt_card

theorem p_dvd_resCard : p ∣ resCard K ι := by
  rw [resCard_eq_pow]
  exact dvd_pow_self _ (resDeg_pos K ι).ne'

variable {K L} [NumberField L]

theorem resDeg_dvd (h : K ≤ L) : resDeg K ι ∣ resDeg L ι := by
  let := inclusionAlgebra (localField_monotone ι h)
  rw [resDeg_eq_finrank, resDeg_eq_finrank]
  exact ⟨_, (Module.finrank_mul_finrank _ (res (localField K ι)) _).symm⟩

theorem resCard_eq_pow_div (h : K ≤ L) :
    resCard L ι = resCard K ι ^ (resDeg L ι / resDeg K ι) := by
  rw [resCard_eq_pow, resCard_eq_pow, ← pow_mul,
    Nat.mul_div_cancel' (resDeg_dvd ι h)]

end Finite

theorem card_res_congr {F L : Type*} [NormedField F] [NormedField L]
    [IsUltrametricDist F] [IsUltrametricDist L]
    (e : F ≃+* L) (he : Isometry e) :
    Nat.card (res F) = Nat.card (res L) := by
  let f := mapRes e.toRingHom he
  refine Nat.card_congr (Equiv.ofBijective f ⟨f.injective, fun x => ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have h : ‖e.symm x‖ ≤ 1 := by
    rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
    exact x.prop
  exact ⟨IsLocalRing.residue _ ⟨e.symm x, h⟩,
    congrArg (IsLocalRing.residue _) (show mapInt e.toRingHom he _ = x from
      Subtype.ext (e.apply_symm_apply x))⟩

@[simp]
theorem resCard_bot : resCard ⊥ ι = p := by
  rw [resCard, localField_bot]
  let e := botEquiv ℚ_[p] (Qpbar p)
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).trans (card_res_qp p)

@[simp]
theorem resDeg_bot : resDeg ⊥ ι = 1 := by
  rw [resDeg, resCard_bot]
  simpa only [pow_one] using Nat.log_pow (Fact.out : p.Prime).one_lt 1

def IsGeoFrobAt (g : GQp p) : Prop :=
  g ∈ localGal K ι ∧ IsGeoFrob g (resCard K ι)

def IsGeoFrobK (σ : GK K) : Prop :=
  ∃ g, IsGeoFrobAt K ι g ∧ resQ ι g = (σ : GQ)

theorem isGeoFrobK_iff {σ : GK K} :
    IsGeoFrobK K ι σ ↔
      ∃ g : localGal K ι, IsGeoFrob (g : GQp p) (resCard K ι) ∧ resK K ι g = σ := by
  constructor
  · rintro ⟨g, ⟨hm, hg⟩, he⟩
    exact ⟨⟨g, hm⟩, hg, Subtype.ext he⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g.prop, hg⟩, rfl⟩

@[simp]
theorem isGeoFrobAt_bot {g : GQp p} :
    IsGeoFrobAt ⊥ ι g ↔ IsGeoFrob g p := by simp [IsGeoFrobAt]

theorem isClosed_isGeoFrobAt : IsClosed {g | IsGeoFrobAt K ι g} :=
  (isClosed_localGal K ι).inter (isClosed_setOf_isGeoFrob ..)

theorem isClosed_isGeoFrobK : IsClosed {σ | IsGeoFrobK K ι σ} :=
  ((isClosed_isGeoFrobAt K ι).isCompact.image (continuous_resQ ι)).isClosed.preimage
    continuous_subtype_val

def SamePlace (ι' : qbar →+* Qpbar p) : Prop :=
  ∀ x : qbar, (x : ℂ) ∈ K → ‖ι x‖ = ‖ι' x‖

theorem SamePlace.refl : SamePlace K ι ι := fun _ _ => rfl

theorem samePlace_iff [NumberField K] (ι' : qbar →+* Qpbar p) :
    SamePlace K ι ι' ↔ ∀ x, ‖emb K ι x‖ = ‖emb K ι' x‖ :=
  ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩

variable {K L ι} {ι' ι'' : qbar →+* Qpbar p}

theorem SamePlace.symm (h : SamePlace K ι ι') :
    SamePlace K ι' ι := fun x hx => (h x hx).symm

theorem SamePlace.trans (h : SamePlace K ι ι') (h' : SamePlace K ι' ι'') :
    SamePlace K ι ι'' := fun x hx => (h x hx).trans (h' x hx)

instance : Trans (SamePlace K (p := p)) (SamePlace K) (SamePlace K) :=
  ⟨SamePlace.trans⟩

theorem SamePlace.of_le (h : SamePlace K ι ι') (hle : L ≤ K) :
    SamePlace L ι ι' := fun x hx => h x (hle hx)

scoped instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

class FrobeniusDensity : Prop where
  dense (K : IntermediateField ℚ ℂ) [NumberField K]
    (P : Nat.Primes → Prop) (h : ∀ᶠ p in cofinite, P p) :
    Dense {σ : GK K | ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p),
      localField K ι = ⊥ ∧ IsGeoFrobK K ι σ}

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite
section
section

namespace OAI.NumberTheory.Transcendence.Arith

open Local Polynomial

def hermiteBound (b d : ℕ) : ℕ :=
  ((b + d + 4).factorial) ^ ((d + 4)^4)

class Hermite : Prop where
  bounded (b d : ℕ) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (hidx : H.index ≤ d)
      (hun : ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
        ∀ g ∈ inertia p, resQ ι g ∈ H) :
      ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
        (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
        ∀ σ : GQ, σ x = x ↔ σ ∈ H
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (b d : ℕ) :
      {H : Subgroup (GK K) | IsOpen (H : Set (GK K)) ∧ H.index ≤ d ∧
        ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
          ∀ (g : localGal K ι), g.val ∈ inertia p → resK K ι g ∈ H}.Finite

end OAI.NumberTheory.Transcendence.Arith
end
end
