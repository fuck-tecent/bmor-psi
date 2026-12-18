import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Conjectures.QuantumProblems.SicAllDimensions.P004

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
namespace SIC
namespace AdmissibleTuple
def IsShiftCoprime (t : AdmissibleTuple) (lam : ℤ) : Prop :=
  IsCoprime (2 * lam + (t.triple.towerDimension : ℤ) - 1) (t.d : ℤ)
end AdmissibleTuple
namespace RankOneAdmissibleTuple
def IsShiftCoprime (t : RankOneAdmissibleTuple) (lam : ℤ) : Prop :=
  t.toAdmissibleTuple.IsShiftCoprime lam
end RankOneAdmissibleTuple
end SIC
end

section
namespace SIC
open scoped IsMulCommutative in
theorem exists_cyclic_quotient (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), Nontrivial (G ⧸ N) ∧ IsCyclic (G ⧸ N) := by
  obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : N.Normal := Subgroup.Normal.of_commutator_le G hle
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN.ne_top
  have : IsMulCommutative (G ⧸ N) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hle
  have : IsSimpleOrder (Subgroup (G ⧸ N)) :=
    (QuotientGroup.comapMk'OrderIso N).isSimpleOrder_iff.mpr
      (Set.isSimpleOrder_Ici_iff_isCoatom.mpr hN)
  have : IsSimpleGroup (G ⧸ N) := ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  exact ⟨N, inferInstance, inferInstance, inferInstance⟩
theorem exists_cyclic_subextension {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [Group.IsSolvable (L ≃ₐ[K] L)]
    (hdegree : Module.finrank K L ≠ 1) :
    ∃ E : IntermediateField K L,
      IsGalois K E ∧ IsCyclic (E ≃ₐ[K] E) ∧ Module.finrank K E ≠ 1 := by
  have : Nontrivial (L ≃ₐ[K] L) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank]
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Module.finrank_pos.ne', hdegree⟩)
  obtain ⟨N, hN, hnontrivial, hcyclic⟩ := exists_cyclic_quotient (L ≃ₐ[K] L)
  let e := IsGalois.normalAutEquivQuotient N
  have : IsGalois K (IntermediateField.fixedField N) :=
    IsGalois.of_fixedField_normal_subgroup N
  have : IsCyclic ((IntermediateField.fixedField N) ≃ₐ[K] (IntermediateField.fixedField N)) :=
    isCyclic_of_surjective e.toMonoidHom e.surjective
  have : Nontrivial ((IntermediateField.fixedField N) ≃ₐ[K] (IntermediateField.fixedField N)) :=
    e.symm.toEquiv.nontrivial
  refine ⟨IntermediateField.fixedField N, inferInstance, inferInstance, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'
theorem exists_intermediateField_finrank_eq_prime {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (h : 1 < Module.finrank K L) :
    ∃ p : ℕ, p.Prime ∧ ∃ E : IntermediateField K L, Module.finrank E L = p := by
  classical
  have hcard : Nat.card (L ≃ₐ[K] L) ≠ 1 := by
    rw [IsGalois.card_aut_eq_finrank]
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  refine ⟨p, hp, IntermediateField.fixedField (Subgroup.zpowers g), ?_⟩
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]
universe u in
theorem IsAbelianGalois.induction_finrank_prime {K : Type*} [Field K]
    {P : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L], Prop}
    (one : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsAbelianGalois K L], Module.finrank K L = 1 → P L)
    (step : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsAbelianGalois K L] (E : IntermediateField K L),
      (Module.finrank E L).Prime → P E → P L)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    P L := by
  classical
  generalize hn : Module.finrank K L = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases hone : n = 1
    · exact one L (hn.trans hone)
    · have hgt : 1 < Module.finrank K L := by
        have hpos : 0 < n := by rw [← hn]; exact Module.finrank_pos
        omega
      obtain ⟨p, hp, E, hEp⟩ := exists_intermediateField_finrank_eq_prime hgt
      have hdegree : Module.finrank K E * p = n := by
        rw [← hEp, Module.finrank_mul_finrank, hn]
      have hlt : Module.finrank K E < n := by
        nlinarith [Module.finrank_pos (R := K) (M := E), hp.two_le]
      exact step L E (hEp ▸ hp) (ih (Module.finrank K E) hlt (L := E) rfl)
section
open scoped IsMulCommutative
private theorem exists_cyclic_subextension_separating {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {g : L ≃ₐ[K] L} (hg : g ≠ 1) :
    ∃ E : IntermediateField K L, IsCyclic (E ≃ₐ[K] E) ∧ g.restrictNormal E ≠ 1 := by
  classical
  let G := L ≃ₐ[K] L
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  obtain ⟨i, hi⟩ : ∃ i : ι, e g i ≠ 1 := by
    by_contra hn
    apply hg
    apply e.injective
    funext i
    simp only [not_exists, not_not] at hn
    simpa using hn i
  let φ : G →* Multiplicative (ZMod (n i)) :=
    (Pi.evalMonoidHom (fun i : ι ↦ Multiplicative (ZMod (n i))) i).comp e.toMonoidHom
  let H : Subgroup G := φ.ker
  have hnot : g ∉ H := by
    change φ g ≠ 1
    simpa [φ, Pi.evalMonoidHom_apply] using hi
  have hcyc : IsCyclic (G ⧸ H) :=
    isCyclic_of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  let E : IntermediateField K L := IntermediateField.fixedField H
  refine ⟨E, isCyclic_of_surjective (IsGalois.normalAutEquivQuotient H).toMonoidHom
      (IsGalois.normalAutEquivQuotient H).surjective, ?_⟩
  intro he
  apply hnot
  rw [← IntermediateField.fixingSubgroup_fixedField H]
  exact (IntermediateField.mem_fixingSubgroup_iff E g).mpr
    ((AlgEquiv.restrictNormal_eq_one_iff E g).mp he)
end
theorem IsAbelianGalois.eq_one_of_forall_isCyclic {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] {g : L ≃ₐ[K] L}
    (h : ∀ E : IntermediateField K L, IsCyclic (E ≃ₐ[K] E) → g.restrictNormal E = 1) :
    g = 1 := by
  by_contra hg
  obtain ⟨E, hcyc, hne⟩ := exists_cyclic_subextension_separating hg
  exact hne (h E hcyc)
end SIC
end

section
noncomputable section
open scoped TensorProduct
namespace SIC
section Map
variable {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing L] [Algebra K L]
  {ι : Type*} {E : ι → Type*} [∀ i, CommRing (E i)] [∀ i, Algebra A (E i)]
  [∀ i, Algebra K (E i)] [∀ i, IsScalarTower K A (E i)]
def baseChangePi (f : ∀ i, L →ₐ[K] E i) : A ⊗[K] L →ₐ[A] ∀ i, E i :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (AlgHom.pi f) fun _ _ ↦ Commute.all _ _
@[simp]
theorem baseChangePi_tmul (f : ∀ i, L →ₐ[K] E i) (a : A) (x : L) (i : ι) :
    baseChangePi f (a ⊗ₜ x) i = algebraMap A (E i) a * f i x := by
  simp [baseChangePi, Algebra.TensorProduct.lift_tmul]
end Map
theorem exists_eq_algebraMap_of_tmul_one_eq_one_tmul {K A L : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] [Ring L] [Algebra K L] [Nontrivial L] {c : A} {a : L}
    (h : c ⊗ₜ[K] (1 : L) = (1 : A) ⊗ₜ[K] a) :
    ∃ k : K, a = algebraMap K L k ∧ c = algebraMap K A k := by
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K L)))
  have hφ1 : φ (1 : L) = 1 := by
    have h1 := LinearMap.congr_fun hφ (1 : K)
    simpa using h1
  let k : K := φ a
  have hc : c = algebraMap K A k := by
    have hh := congrArg (TensorProduct.rid K A) (congrArg (LinearMap.lTensor A φ) h)
    simpa [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφ1,
      Algebra.algebraMap_eq_smul_one, k] using hh
  have ha : a = algebraMap K L k := by
    apply (Algebra.TensorProduct.includeRight_injective
      (RingHom.injective (algebraMap K A)))
    change (1 : A) ⊗ₜ[K] a = (1 : A) ⊗ₜ[K] algebraMap K L k
    calc
      _ = c ⊗ₜ[K] 1 := h.symm
      _ = _ := by rw [hc]; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  exact ⟨k, ha, hc⟩
theorem surjective_of_denseRange_tmul {K A L B : Type*} [CommRing K] [NontriviallyNormedField A]
    [CompleteSpace A] [Algebra K A] [AddCommGroup L] [Module K L] [Module.Finite K L]
    [AddCommGroup B] [Module A B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul A B] [T2Space B] (Φ : A ⊗[K] L →ₗ[A] B)
    (h : DenseRange fun x : L ↦ Φ ((1 : A) ⊗ₜ x)) :
    Function.Surjective Φ := by
  have : FiniteDimensional A (A ⊗[K] L) := inferInstance
  rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
  apply DenseRange.closure_range
  exact h.mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(1 : A) ⊗ₜ x, rfl⟩)
theorem unitsMap_norm_algebraMap {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] (x : kˣ) :
    Units.map (Algebra.norm k : E →* k) (Units.map (algebraMap k E) x) =
      x ^ Module.finrank k E := by
  apply Units.ext
  exact Algebra.norm_algebraMap (S := E) (x : k)
theorem pow_mem_range_unitsMap_norm {k E : Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] {n : ℕ} (hd : Module.finrank k E ∣ n) (x : kˣ) :
    x ^ n ∈ (Units.map (Algebra.norm k : E →* k)).range := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨Units.map (algebraMap k E) (x ^ m), ?_⟩
  rw [unitsMap_norm_algebraMap, ← pow_mul, Nat.mul_comm]
theorem unitsMap_norm_surjective_of_finrank_eq_one {k E : Type*} [Field k] [Field E]
    [Algebra k E] (h : Module.finrank k E = 1) :
    Function.Surjective (Units.map (Algebra.norm k : E →* k)) := by
  intro x
  refine ⟨Units.map (algebraMap k E) x, ?_⟩
  apply Units.ext
  change Algebra.norm k (algebraMap k E (x : k)) = (x : k)
  rw [Algebra.norm_algebraMap, h, pow_one]
theorem continuous_algebraNorm_of_continuousSMul
    {k E : Type*} [NontriviallyNormedField k] [CompleteSpace k]
    [Ring E] [Algebra k E] [Module.Finite k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [ContinuousSMul k E] [ContinuousMul E] :
    Continuous (Algebra.norm k : E → k) := by
  let b := Module.finBasis k E
  change Continuous fun x : E ↦ LinearMap.det ((Algebra.lmul k E) x)
  have hmat : Continuous fun x : E ↦
      LinearMap.toMatrix b b ((Algebra.lmul k E) x) := by
    apply continuous_matrix
    intro i j
    have heq : (fun a : E ↦ LinearMap.toMatrix b b ((Algebra.lmul k E) a) i j) =
        (fun a : E ↦ (b.repr (a * b j)) i) := by
      funext a
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [heq]
    exact (continuous_apply i).comp <|
      (continuous_equivFun_basis b).comp (continuous_id.mul continuous_const)
  have hdet := hmat.matrix_det
  convert hdet using 1
  funext x
  exact (LinearMap.det_toMatrix b _).symm
section Norm
universe u v
private theorem det_pi_family_equiv {R : Type*} [CommRing R] {α β : Type u}
    [Fintype α] [Fintype β] (e : α ≃ β) {N : β → Type v}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)]
    (g : ∀ i, N i →ₗ[R] N i)
    (h : LinearMap.det (LinearMap.pi fun i : α => g (e i) ∘ₗ LinearMap.proj i) =
      ∏ i : α, LinearMap.det (g (e i))) :
    LinearMap.det (LinearMap.pi fun i : β => g i ∘ₗ LinearMap.proj i) =
      ∏ i, LinearMap.det (g i) := by
  let p := LinearEquiv.piCongrLeft R N e
  have hc : (LinearMap.pi fun i : β => g i ∘ₗ LinearMap.proj i) =
      (p : _ →ₗ[R] _) ∘ₗ
        (LinearMap.pi fun i : α => g (e i) ∘ₗ LinearMap.proj i) ∘ₗ
        (p.symm : _ →ₗ[R] _) := by
    apply LinearMap.ext
    intro y
    funext i
    rcases e.surjective i with ⟨a, rfl⟩
    change g (e a) (y (e a)) =
      (Equiv.piCongrLeft N e)
        (fun j => g (e j) ((Equiv.piCongrLeft N e).symm y j)) (e a)
    simp
  rw [hc, LinearMap.det_conj, h]
  exact Fintype.prod_equiv e (fun i => LinearMap.det (g (e i)))
    (fun i => LinearMap.det (g i)) (by intro i; rfl)
private theorem det_pi_family_option {R : Type*} [CommRing R] {α : Type u} [Fintype α]
    {N : Option α → Type v} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)]
    (g : ∀ i, N i →ₗ[R] N i)
    (h : LinearMap.det (LinearMap.pi fun i : α => g (some i) ∘ₗ LinearMap.proj i) =
      ∏ i : α, LinearMap.det (g (some i))) :
    LinearMap.det (LinearMap.pi fun i : Option α => g i ∘ₗ LinearMap.proj i) =
      ∏ i, LinearMap.det (g i) := by
  let p := LinearEquiv.piOptionEquivProd R (M := N)
  have hc : (LinearMap.pi fun i : Option α => g i ∘ₗ LinearMap.proj i) =
      (p.symm : _ →ₗ[R] _) ∘ₗ
        LinearMap.prodMap (g none)
          (LinearMap.pi fun i : α => g (some i) ∘ₗ LinearMap.proj i) ∘ₗ
        (p : _ →ₗ[R] _) := by
    apply LinearMap.ext
    intro y
    funext i
    cases i <;> rfl
  rw [hc]
  calc
    LinearMap.det ((p.symm : _ →ₗ[R] _) ∘ₗ
        LinearMap.prodMap (g none)
          (LinearMap.pi fun i : α => g (some i) ∘ₗ LinearMap.proj i) ∘ₗ
        (p : _ →ₗ[R] _)) =
        LinearMap.det (LinearMap.prodMap (g none)
          (LinearMap.pi fun i : α => g (some i) ∘ₗ LinearMap.proj i)) := by
            simpa using LinearMap.det_conj
              (LinearMap.prodMap (g none)
                (LinearMap.pi fun i : α => g (some i) ∘ₗ LinearMap.proj i)) p.symm
    _ = ∏ i, LinearMap.det (g i) := by
      rw [LinearMap.det_prodMap, h]
      simp
theorem det_pi_family {R : Type*} [CommRing R] {ι : Type u} [Fintype ι]
    {M : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : ∀ i, M i →ₗ[R] M i) :
    LinearMap.det (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      ∏ i, LinearMap.det (f i) := by
  classical
  let P : ∀ (α : Type u) [Fintype α], Prop := fun α _ =>
    ∀ (N : α → Type v) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      [∀ i, Module.Free R (N i)] [∀ i, Module.Finite R (N i)]
      (g : ∀ i, N i →ₗ[R] N i),
      LinearMap.det (LinearMap.pi fun i => g i ∘ₗ LinearMap.proj i) =
        ∏ i, LinearMap.det (g i)
  have hp : P ι := by
    refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ ι
    · intro α β _ e ih N _ _ _ _ g
      exact @det_pi_family_equiv R _ α β (Fintype.ofEquiv β e.symm) inferInstance
        e N inferInstance inferInstance inferInstance inferInstance g
        (ih (fun i => N (e i)) (fun i => g (e i)))
    · intro N _ _ _ _ g
      simpa using (LinearMap.det_eq_one_of_subsingleton
        (LinearMap.pi fun i : PEmpty => g i ∘ₗ LinearMap.proj i))
    · intro α _ ih N _ _ _ _ g
      exact det_pi_family_option g (ih (fun i => N (some i)) (fun i => g (some i)))
  exact hp M f
theorem algebraNorm_one_tmul {K A L : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing L] [Algebra K L] [Module.Free K L] [Module.Finite K L] (x : L) :
    Algebra.norm A ((1 : A) ⊗ₜ[K] x) = algebraMap K A (Algebra.norm K x) := by
  have h : Algebra.lmul A (A ⊗[K] L) ((1 : A) ⊗ₜ x) =
      (Algebra.lmul K L x).baseChange A := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a y => simp [Algebra.coe_lmul_eq_mul, LinearMap.baseChange_tmul]
    | add t u ht hu =>
        change (1 ⊗ₜ[K] x) * (t + u) = _
        rw [mul_add, map_add]
        exact congrArg₂ (· + ·) ht hu
  rw [Algebra.norm_apply, h, LinearMap.det_baseChange, ← Algebra.norm_apply]
theorem algebraNorm_pi {A ι : Type*} [CommRing A] [Fintype ι] {E : ι → Type*}
    [∀ i, CommRing (E i)] [∀ i, Algebra A (E i)] [∀ i, Module.Free A (E i)]
    [∀ i, Module.Finite A (E i)] (x : ∀ i, E i) :
    Algebra.norm A x = ∏ i, Algebra.norm A (x i) := by
  have h : Algebra.lmul A (∀ i, E i) x =
      LinearMap.pi (fun i => Algebra.lmul A (E i) (x i) ∘ₗ LinearMap.proj i) := by
    apply LinearMap.ext
    intro y
    funext i
    rfl
  rw [Algebra.norm_apply, h, det_pi_family]
  simp_rw [← Algebra.norm_apply]
variable {K A L : Type*} [Field K] [Field A] [Algebra K A] [Field L] [Algebra K L]
theorem algebraMap_norm_eq_prod_of_algEquiv [FiniteDimensional K L] {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra A (E i)]
    [∀ i, FiniteDimensional A (E i)] (e : A ⊗[K] L ≃ₐ[A] ∀ i, E i) (x : L) :
    algebraMap K A (Algebra.norm K x) = ∏ i, Algebra.norm A (e ((1 : A) ⊗ₜ x) i) := by
  rw [← algebraNorm_one_tmul, ← Algebra.norm_eq_of_algEquiv e, algebraNorm_pi]
theorem finrank_eq_sum_of_algEquiv [FiniteDimensional K L] {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra A (E i)]
    [∀ i, FiniteDimensional A (E i)]
    (e : A ⊗[K] L ≃ₐ[A] ∀ i, E i) :
    Module.finrank K L = ∑ i, Module.finrank A (E i) := by
  rw [← Module.finrank_baseChange (R := A) (S := K) (M' := L),
    e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
end Norm
end SIC
end
end

section
namespace SIC
section Galois
variable {F E H : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Group H]
theorem bijective_of_injective_of_card_eq_finrank (φ : H →* (E ≃ₐ[F] E))
    (hφ : Function.Injective φ) (hcard : Nat.card H = Module.finrank F E) :
    Function.Bijective φ := by
  have hle : Nat.card (E ≃ₐ[F] E) ≤ Nat.card H := by
    rw [hcard]
    exact (Nat.card_le_card_of_injective _ AlgEquiv.coe_toAlgHom_injective).trans
      (card_algHom_le_finrank F E E)
  exact hφ.bijective_of_nat_card_le hle
theorem isGalois_of_injective_of_card_eq_finrank (φ : H →* (E ≃ₐ[F] E))
    (hφ : Function.Injective φ) (hcard : Nat.card H = Module.finrank F E) : IsGalois F E := by
  apply IsGalois.of_card_aut_eq_finrank F E
  exact (Nat.card_eq_of_bijective φ
    (bijective_of_injective_of_card_eq_finrank φ hφ hcard)).symm.trans hcard
theorem mem_range_algebraMap_iff_of_surjective [IsGalois F E] (φ : H →* (E ≃ₐ[F] E))
    (hφ : Function.Surjective φ) (x : E) :
    x ∈ (algebraMap F E).range ↔ ∀ h, φ h x = x := by
  change x ∈ Set.range (algebraMap F E) ↔ ∀ h, φ h x = x
  rw [← IntermediateField.mem_bot, IsGalois.mem_bot_iff_fixed]
  constructor
  · intro hx h
    exact hx (φ h)
  · intro hx σ
    obtain ⟨h, rfl⟩ := hφ σ
    exact hx h
theorem algebraMap_norm_eq_prod_of_bijective [IsGalois F E] [Fintype H]
    (φ : H →* (E ≃ₐ[F] E)) (hφ : Function.Bijective φ) (x : E) :
    algebraMap F E (Algebra.norm F x) = ∏ h : H, φ h x := by
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_bijective φ hφ (fun h ↦ φ h x) (fun σ ↦ σ x)
    (fun _ ↦ rfl)).symm
end Galois
section Units
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem mem_range_unitsMap_iff (x : Eˣ) :
    x ∈ (Units.map (algebraMap F E : F →* E)).range ↔ (x : E) ∈ (algebraMap F E).range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h
      have : (x : E) = 0 := by simpa [h] using hy.symm
      exact x.ne_zero this
    refine ⟨Units.mk0 y hy0, Units.ext ?_⟩
    simpa using hy
variable [FiniteDimensional F E]
theorem range_unitsMap_algebraMap [IsGalois F E] :
    (Units.map (algebraMap F E : F →* E)).range = FixedPoints.subgroup (E ≃ₐ[F] E) Eˣ := by
  apply Subgroup.ext
  intro x
  rw [FixedPoints.mem_subgroup]
  rw [mem_range_unitsMap_iff]
  constructor
  · rintro ⟨y, hy⟩ σ
    apply Units.ext
    change σ (x : E) = (x : E)
    simpa only [hy] using σ.commutes y
  · intro hx
    exact (IsGalois.mem_range_algebraMap_iff_fixed (x : E)).2
      (fun σ => congrArg Units.val (hx σ))
end Units
end SIC
end

section
namespace SIC
theorem eq_card_stabilizer_of_sum_eq_card {G X ι : Type*} [Group G] [MulAction G X]
    [Fintype ι] (p : ι → X) (hp : Function.Injective p)
    (horbit : ∀ i, MulAction.orbit G (p i) = Set.range p) (f : ι → ℕ) (hf : ∀ i j, f i = f j)
    (hsum : ∑ i, f i = Nat.card G) (i : ι) :
    f i = Nat.card (MulAction.stabilizer G (p i)) := by
  have hindex : (MulAction.stabilizer G (p i)).index = Fintype.card ι := by
    rw [MulAction.index_stabilizer, horbit i, Set.ncard_range_of_injective hp]
    simp
  have hsum' : Fintype.card ι * f i = Nat.card G := by
    simpa [Finset.sum_const_nat (s := Finset.univ) (m := f i)
      (fun j _ ↦ hf j i)] using hsum
  have hcard := (MulAction.stabilizer G (p i)).card_mul_index
  rw [hindex] at hcard
  rw [mul_comm] at hsum'
  exact Nat.mul_right_cancel (Fintype.card_pos_iff.mpr ⟨i⟩) (hsum'.trans hcard.symm)
def stabilizerEquivSmulEq {G X : Type*} [Group G] [MulAction G X] {x x' : X} (τ : G)
    (hτ : τ • x' = x) : MulAction.stabilizer G x' ≃ {σ : G // σ • x' = x} where
  toFun δ := ⟨τ * δ, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp δ.2, hτ]⟩
  invFun σ := ⟨τ⁻¹ * σ, by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, σ.2, ← hτ, inv_smul_smul]⟩
  left_inv δ := by
    apply Subtype.ext
    simp
  right_inv σ := by
    apply Subtype.ext
    simp
@[simp]
theorem coe_stabilizerEquivSmulEq_apply {G X : Type*} [Group G] [MulAction G X] {x x' : X}
    (τ : G) (hτ : τ • x' = x) (δ : MulAction.stabilizer G x') :
    (stabilizerEquivSmulEq τ hτ δ : G) = τ * δ :=
  rfl
theorem prod_eq_prod_prod_smul_eq {G X ι M : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype ι] [CommMonoid M] (p : ι → X) (hp : Function.Injective p) {x : X}
    (horbit : ∀ σ : G, ∃ i, σ • p i = x) [∀ i, Fintype {σ : G // σ • p i = x}]
    (f : G → M) :
    ∏ σ, f σ = ∏ i, ∏ σ : {σ : G // σ • p i = x}, f σ := by
  classical
  choose g hg using horbit
  have key (σ : G) (i : ι) : g σ = i ↔ σ • p i = x :=
    ⟨fun h ↦ h ▸ hg σ, fun h ↦ hp ((smul_left_cancel_iff σ).mp ((hg σ).trans h.symm))⟩
  rw [← Fintype.prod_fiberwise g f]
  exact Fintype.prod_congr _ _ fun i ↦
    Fintype.prod_equiv (Equiv.subtypeEquivRight (key · i)) _ _ fun _ ↦ rfl
end SIC
end

section
namespace SIC
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem algEquiv_normalBasis (τ σ : L ≃ₐ[K] L) :
    τ (IsGalois.normalBasis K L σ) = IsGalois.normalBasis K L (τ * σ) := by
  rw [IsGalois.normalBasis_apply σ, IsGalois.normalBasis_apply (τ * σ),
    AlgEquiv.mul_apply]
theorem normalBasis_repr_algEquiv (τ : L ≃ₐ[K] L) (x : L) (σ : L ≃ₐ[K] L) :
    (IsGalois.normalBasis K L).repr (τ x) σ = (IsGalois.normalBasis K L).repr x (τ⁻¹ * σ) := by
  let b := IsGalois.normalBasis K L
  have hx : τ x = ∑ ρ : L ≃ₐ[K] L, b.repr x ρ • b (τ * ρ) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
    congr 1
    ext ρ
    rw [algEquiv_normalBasis]
  have hsum : (∑ ρ : L ≃ₐ[K] L, b.repr x ρ • b (τ * ρ)) =
      ∑ ρ : L ≃ₐ[K] L, b.repr x (τ⁻¹ * ρ) • b ρ := by
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro ρ
    simp
  rw [hx, hsum, b.repr_sum_self]
theorem normalBasis_repr_sum_algEquiv (x : L) :
    (IsGalois.normalBasis K L).repr (∑ σ : L ≃ₐ[K] L, σ x) 1 =
      ∑ σ : L ≃ₐ[K] L, (IsGalois.normalBasis K L).repr x σ := by
  let b := IsGalois.normalBasis K L
  rw [map_sum]
  rw [Finsupp.finsetSum_apply]
  simp_rw [normalBasis_repr_algEquiv, mul_one]
  apply Fintype.sum_equiv (Equiv.inv (L ≃ₐ[K] L))
  intro σ
  simp
end SIC
end

section
noncomputable section
open IsDedekindDomain NumberField Polynomial
open scoped IntermediateField
namespace SIC
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω]
  [Algebra K Ω] [IsScalarTower K L Ω]
theorem fieldRange_sup_adjoin_eq_top {M : ℕ} [NeZero M]
    [IsCyclotomicExtension {M} L Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) :
    (IsScalarTower.toAlgHom K L Ω).fieldRange ⊔ K⟮ζ⟯ = ⊤ := by
  let F := (IsScalarTower.toAlgHom K L Ω).fieldRange
  have htop : L⟮ζ⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra L {ζ}
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  apply eq_top_iff.mpr
  intro x _
  have hx : x ∈ L⟮ζ⟯ := by rw [htop]; trivial
  refine IntermediateField.adjoin_induction L
    (motive := fun x _ => x ∈ F ⊔ K⟮ζ⟯) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hy' : y = ζ := Set.mem_singleton_iff.mp hy
    subst y
    exact (le_sup_right : K⟮ζ⟯ ≤ F ⊔ K⟮ζ⟯)
      (IntermediateField.mem_adjoin_simple_self K ζ)
  · intro y
    exact (le_sup_left : F ≤ F ⊔ K⟮ζ⟯)
      (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
  · intro x y hx hy ihx ihy
    exact add_mem ihx ihy
  · intro x hx ihx
    exact inv_mem ihx
  · intro x y hx hy ihx ihy
    exact mul_mem ihx ihy
private theorem coprime_cyclotomic_discr [NumberField L] {C : Type*} [Field C]
    [NumberField C] {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} ℚ C]
    (h : IsCoprime (NumberField.discr L) (M : ℤ)) :
    IsCoprime (NumberField.discr C) (NumberField.discr L) := by
  have hc : (NumberField.discr L).natAbs.Coprime M := by
    simpa only [Int.natAbs_natCast] using (Int.isCoprime_iff_nat_coprime.mp h)
  rw [Int.isCoprime_iff_nat_coprime,
    IsCyclotomicExtension.Rat.natAbs_discr M C]
  exact (hc.symm.pow_left M.totient).coprime_div_left
    (Nat.prod_primeFactors_pow_totient_ediv_dvd M)
private theorem finrank_eq_finrank_fieldRange :
    Module.finrank L Ω =
      Module.finrank (IsScalarTower.toAlgHom K L Ω).fieldRange Ω := by
  apply Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom K L Ω).equivFieldRange.toRingEquiv (RingEquiv.refl Ω)
  ext x
  rfl
theorem finrank_of_isCoprime_discr [NumberField L] {M : ℕ} [NeZero M]
    [IsCyclotomicExtension {M} L Ω]
    (h : IsCoprime (NumberField.discr L) (M : ℤ)) : Module.finrank L Ω = M.totient := by
  have : NumberField Ω := IsCyclotomicExtension.numberField {M} L Ω
  let ζ := IsCyclotomicExtension.zeta M L Ω
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M L Ω
  let F : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ L Ω).fieldRange
  let C : IntermediateField ℚ Ω := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {M} ℚ C :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {M} ℚ C
  have hdiscr : NumberField.discr L = NumberField.discr F :=
    NumberField.discr_eq_discr_of_algEquiv L
      (IsScalarTower.toAlgHom ℚ L Ω).equivFieldRange
  have hcpr : IsCoprime (NumberField.discr C) (NumberField.discr F) := by
    rw [← hdiscr]
    exact coprime_cyclotomic_discr (C := C) h
  have hdisj : C.LinearDisjoint F :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr Ω C F hcpr
  have hsup : C ⊔ F = ⊤ := by
    rw [sup_comm]
    exact fieldRange_sup_adjoin_eq_top (K := ℚ) (L := L) (Ω := Ω) hζ
  have hdegreeF : Module.finrank F Ω = M.totient := by
    rw [hdisj.finrank_right_eq_finrank hsup,
      IsCyclotomicExtension.Rat.finrank M C]
  exact (finrank_eq_finrank_fieldRange (K := ℚ) (L := L) (Ω := Ω)).trans hdegreeF
theorem isGalois_of_isCyclotomicExtension [IsGalois K L]
    {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} L Ω] : IsGalois K Ω := by
  have : IsGalois L Ω := IsCyclotomicExtension.isGalois {M} L Ω
  have : Algebra.IsIntegral K Ω := Algebra.IsIntegral.trans L
  have : Algebra.IsSeparable K Ω := Algebra.IsSeparable.trans K L Ω
  let ζ := IsCyclotomicExtension.zeta M L Ω
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M L Ω
  let F : IntermediateField K Ω := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let C : IntermediateField K Ω := K⟮ζ⟯
  have : IsGalois K F :=
    IsGalois.of_algEquiv (IsScalarTower.toAlgHom K L Ω).equivFieldRange
  have : IsCyclotomicExtension {M} K C :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : IsGalois K C := IsCyclotomicExtension.isGalois {M} K C
  have htop : F ⊔ C = ⊤ := fieldRange_sup_adjoin_eq_top hζ
  have hnormal : Normal K Ω :=
    Normal.of_algEquiv ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  exact isGalois_iff.mpr ⟨inferInstance, hnormal⟩
theorem IsPrimitiveRoot.algEquiv_ext [Normal K L] {M : ℕ} [NeZero M]
    [IsCyclotomicExtension {M} L Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    {g₁ g₂ : Ω ≃ₐ[K] Ω} (hL : g₁.restrictNormal L = g₂.restrictNormal L)
    (hroot : g₁ ζ = g₂ ζ) : g₁ = g₂ := by
  apply AlgEquiv.ext
  intro x
  have htop : L⟮ζ⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra L {ζ}
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have hx : x ∈ L⟮ζ⟯ := by rw [htop]; trivial
  refine IntermediateField.adjoin_induction L
    (motive := fun x _ => g₁ x = g₂ x) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hy' : y = ζ := Set.mem_singleton_iff.mp hy
    subst y
    exact hroot
  · intro y
    calc
      g₁ (algebraMap L Ω y) = algebraMap L Ω (g₁.restrictNormal L y) := by
        rw [AlgEquiv.restrictNormal_commutes]
      _ = algebraMap L Ω (g₂.restrictNormal L y) := by rw [hL]
      _ = g₂ (algebraMap L Ω y) := by rw [AlgEquiv.restrictNormal_commutes]
  · intro x y hx hy ihx ihy
    simp [ihx, ihy]
  · intro x hx ihx
    simp [ihx]
  · intro x y hx hy ihx ihy
    simp [ihx, ihy]
theorem injective_restrictNormal_prod_autToPow [Normal K L]
    {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} L Ω]
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) :
    Function.Injective (fun g : Ω ≃ₐ[K] Ω ↦ (g.restrictNormal L, hζ.autToPow K g)) := by
  intro g₁ g₂ h
  have hL : g₁.restrictNormal L = g₂.restrictNormal L := congrArg Prod.fst h
  have hpow : hζ.autToPow K g₁ = hζ.autToPow K g₂ := congrArg Prod.snd h
  apply IsPrimitiveRoot.algEquiv_ext hζ hL
  rw [← hζ.autToPow_spec K g₁, ← hζ.autToPow_spec K g₂, hpow]
theorem bijective_restrictNormal_prod_autToPow [IsGalois K L] [FiniteDimensional K L]
    {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} L Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    (hdegree : Module.finrank L Ω = M.totient) :
    Function.Bijective fun g : Ω ≃ₐ[K] Ω ↦ (g.restrictNormal L, hζ.autToPow K g) := by
  classical
  have : FiniteDimensional L Ω := IsCyclotomicExtension.finite_of_singleton M L Ω
  have : FiniteDimensional K Ω := FiniteDimensional.trans K L Ω
  have : IsGalois K Ω :=
    isGalois_of_isCyclotomicExtension (K := K) (L := L) (Ω := Ω) (M := M)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact injective_restrictNormal_prod_autToPow hζ
  · calc
      Fintype.card (Ω ≃ₐ[K] Ω) = Module.finrank K Ω := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      _ = Module.finrank K L * Module.finrank L Ω :=
        (Module.finrank_mul_finrank K L Ω).symm
      _ = Module.finrank K L * M.totient := by
        rw [hdegree]
      _ = Fintype.card (L ≃ₐ[K] L) * Fintype.card (ZMod M)ˣ := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
          ZMod.card_units_eq_totient]
      _ = Fintype.card ((L ≃ₐ[K] L) × (ZMod M)ˣ) :=
        (Fintype.card_prod _ _).symm
theorem isAbelianGalois_of_isCyclotomicExtension
    [IsAbelianGalois K L] {M : ℕ} [NeZero M] [IsCyclotomicExtension {M} L Ω] :
    IsAbelianGalois K Ω := by
  have : IsGalois L Ω := IsCyclotomicExtension.isGalois {M} L Ω
  have : Algebra.IsIntegral K Ω := Algebra.IsIntegral.trans L
  let ζ := IsCyclotomicExtension.zeta M L Ω
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M L Ω
  let F : IntermediateField K Ω := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let C : IntermediateField K Ω := K⟮ζ⟯
  have : IsAbelianGalois K F :=
    IsAbelianGalois.of_algHom (IsScalarTower.toAlgHom K L Ω).equivFieldRange.symm.toAlgHom
  have : IsCyclotomicExtension {M} K C :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : IsAbelianGalois K C := IsCyclotomicExtension.isAbelianGalois {M} K C
  have htop : F ⊔ C = ⊤ := fieldRange_sup_adjoin_eq_top hζ
  have : IsAbelianGalois K ↥(F ⊔ C) :=
    IsAbelianGalois.sup (F := K) (E := Ω) F C
  exact IsAbelianGalois.of_algHom
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toAlgHom
end SIC
universe u v
namespace SIC.CyclotomicBaseChange
variable (p : ℕ) [Fact p.Prime] (K : Type u) (L : Type v) [Field K] [Field L]
  [CharZero K] [CharZero L] [Algebra K L] [FiniteDimensional K L]
def base : IntermediateField K (CyclotomicField p L) :=
  IntermediateField.adjoin K {IsCyclotomicExtension.zeta p L (CyclotomicField p L)}
local instance finiteDimensional_top : FiniteDimensional K (CyclotomicField p L) := by
  have : FiniteDimensional L (CyclotomicField p L) :=
    IsCyclotomicExtension.finite_of_singleton p L (CyclotomicField p L)
  exact FiniteDimensional.trans K L (CyclotomicField p L)
def primitiveRoot : base p K L :=
  ⟨IsCyclotomicExtension.zeta p L (CyclotomicField p L),
    IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
omit [CharZero K] [FiniteDimensional K L] in
@[simp] theorem algebraMap_primitiveRoot :
    algebraMap (base p K L) (CyclotomicField p L) (primitiveRoot p K L) =
      IsCyclotomicExtension.zeta p L (CyclotomicField p L) := rfl
omit [CharZero K] [FiniteDimensional K L] in
theorem primitiveRoot_spec : IsPrimitiveRoot (primitiveRoot p K L) p := by
  exact (IsCyclotomicExtension.zeta_spec p L (CyclotomicField p L)).of_map_of_injective
    (f := algebraMap (base p K L) (CyclotomicField p L))
    (algebraMap (base p K L) (CyclotomicField p L)).injective
omit [CharZero K] in
instance isCyclotomicExtension : IsCyclotomicExtension {p} K (base p K L) :=
  IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension K
    (IsCyclotomicExtension.zeta_spec p L (CyclotomicField p L))
omit [CharZero K] in
instance isGalois_base : IsGalois K (base p K L) :=
  IsCyclotomicExtension.isGalois {p} K (base p K L)
omit [CharZero K] in
theorem finrank_base_dvd : Module.finrank K (base p K L) ∣ p - 1 := by
  have hζ := primitiveRoot_spec p K L
  have h := Subgroup.card_dvd_of_injective (hζ.autToPow K) (hζ.autToPow_injective K)
  rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ZMod.card_units] at h
  exact h
omit [CharZero K] in
theorem coprime_finrank_base : p.Coprime (Module.finrank K (base p K L)) := by
  apply Nat.Coprime.of_dvd_right (finrank_base_dvd p K L)
  exact (Nat.coprime_self_sub_right (Nat.Prime.one_lt (Fact.out : p.Prime)).le).2
    (Nat.coprime_one_right p)
private def original : IntermediateField K (CyclotomicField p L) :=
  (IsScalarTower.toAlgHom K L (CyclotomicField p L)).fieldRange
omit [CharZero K] [FiniteDimensional K L] in
private theorem base_sup_original : base p K L ⊔ original p K L = ⊤ := by
  rw [sup_comm]
  exact SIC.fieldRange_sup_adjoin_eq_top
    (IsCyclotomicExtension.zeta_spec p L (CyclotomicField p L))
omit [CharZero K] in
theorem finrank_extension (hdegree : Module.finrank K L = p) :
    Module.finrank (base p K L) (CyclotomicField p L) = p := by
  have he : Module.finrank K (original p K L) = Module.finrank K L :=
    (IsScalarTower.toAlgHom K L (CyclotomicField p L)).equivFieldRange.toLinearEquiv.finrank_eq.symm
  have hcoprime : (Module.finrank K (base p K L)).Coprime
      (Module.finrank K (original p K L)) := by
    rw [he, hdegree]
    exact (coprime_finrank_base p K L).symm
  have hdisjoint := IntermediateField.LinearDisjoint.of_finrank_coprime hcoprime
  rw [hdisjoint.finrank_left_eq_finrank (base_sup_original p K L), he, hdegree]
variable [IsGalois K L]
instance isGalois_extension : IsGalois (base p K L) (CyclotomicField p L) := by
  have : IsGalois K (original p K L) :=
    IsGalois.of_algEquiv (IsScalarTower.toAlgHom K L (CyclotomicField p L)).equivFieldRange
  exact IsGalois.sup_right (original p K L) (base p K L)
    (by rw [sup_comm, base_sup_original p K L])
end SIC.CyclotomicBaseChange
end
end

section
noncomputable section
namespace SIC
variable (K : Type*) [Field K]
def kummerExtension (n : ℕ) (B : Subgroup Kˣ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {x | ∃ b : B, x ^ n = algebraMap K _ (b.val : K)}
variable {K} {n : ℕ} {B : Subgroup Kˣ}
theorem root_mem_kummerExtension (b : B) {x : AlgebraicClosure K}
    (hx : x ^ n = algebraMap K _ (b.val : K)) : x ∈ kummerExtension K n B :=
  IntermediateField.subset_adjoin K _ ⟨b, hx⟩
theorem kummerExtension_le_iff (E : IntermediateField K (AlgebraicClosure K)) :
    kummerExtension K n B ≤ E ↔
      ∀ b : B, ∀ x : AlgebraicClosure K, x ^ n = algebraMap K _ (b.val : K) → x ∈ E := by
  rw [kummerExtension, IntermediateField.adjoin_le_iff]
  exact ⟨fun h b x hx ↦ h ⟨b, hx⟩, fun h x ⟨b, hx⟩ ↦ h b x hx⟩
theorem kummerExtension_algHom_ext {F : Type*} [Semiring F] [Algebra K F]
    {f g : kummerExtension K n B →ₐ[K] F}
    (h : ∀ b : B, ∀ x : kummerExtension K n B,
      x ^ n = algebraMap K _ (b.val : K) → f x = g x) : f = g := by
  apply IntermediateField.adjoin_algHom_ext K
  rintro x ⟨b, hx⟩
  exact h b ⟨x, root_mem_kummerExtension b hx⟩ (Subtype.ext hx)
theorem kummerExtension_adjoin_radicals_eq_top (n : ℕ) (B : Subgroup Kˣ) :
    IntermediateField.adjoin K {x : kummerExtension K n B | ∃ b : B,
      x ^ n = algebraMap K _ (b.val : K)} = ⊤ := by
  let E := IntermediateField.adjoin K {x : kummerExtension K n B | ∃ b : B,
    x ^ n = algebraMap K _ (b.val : K)}
  have hle : kummerExtension K n B ≤ IntermediateField.lift E := by
    apply (kummerExtension_le_iff _).mpr
    intro b x hx
    refine ⟨⟨x, root_mem_kummerExtension b hx⟩, ?_, rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨b, Subtype.ext hx⟩
  apply top_unique
  intro x _
  exact (IntermediateField.mem_lift x).mp (hle x.property)
theorem exists_root_kummerExtension (hn : 0 < n) (b : B) :
    ∃ x : kummerExtension K n B, x ^ n = algebraMap K _ (b.val : K) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) (b.val : K)) hn
  exact ⟨⟨x, root_mem_kummerExtension b hx⟩, Subtype.ext hx⟩
variable (K) (n : ℕ) (L : Type*) [Field L] [Algebra K L]
def kummerRadicands : Subgroup Kˣ where
  carrier := {b | ∃ x : L, x ^ n = algebraMap K L (b : K)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by simp [mul_pow, hx, hy]⟩
  inv_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨x⁻¹, by simp [inv_pow, hx]⟩
variable {K n L}
theorem exists_base_mul_of_pow_eq {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) {x y : L} (hxy : x ^ n = y ^ n) :
    ∃ i : ℕ, i < n ∧ x = algebraMap K L (ζ ^ i) * y := by
  have hx := (Polynomial.mem_nthRoots hn).2 hxy
  rw [(hζ.map_of_injective (algebraMap K L).injective).nthRoots_eq rfl] at hx
  obtain ⟨i, hi, heq⟩ := Multiset.mem_map.mp hx
  exact ⟨i, Multiset.mem_range.mp hi, by simpa using heq.symm⟩
private theorem root_mem_of_root (hn : 0 < n)
    (E : IntermediateField K (AlgebraicClosure K))
    (hμ : ∀ z : AlgebraicClosure K, z ^ n = 1 → z ∈ E) {b : Kˣ}
    (hb : b ∈ kummerRadicands K n E) {x : AlgebraicClosure K}
    (hx : x ^ n = algebraMap K _ (b : K)) : x ∈ E := by
  obtain ⟨y, hy⟩ := hb
  have hy' : (y.val : AlgebraicClosure K) ^ n = algebraMap K _ (b : K) :=
    congrArg Subtype.val hy
  have hb0 : algebraMap K (AlgebraicClosure K) (b : K) ≠ 0 :=
    (map_ne_zero (algebraMap K (AlgebraicClosure K))).2 b.ne_zero
  have hμxy : (x / y.val) ^ n = 1 := by rw [div_pow, hx, hy', div_self hb0]
  have hy0 : (y.val : AlgebraicClosure K) ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow hn.ne'] at hy'
    exact hb0 hy'.symm
  simpa only [div_mul_cancel₀ x hy0] using E.mul_mem (hμ _ hμxy) y.property
theorem kummerExtension_finiteDimensional (hn : 0 < n) (hB : B.FG) :
    FiniteDimensional K (kummerExtension K n B) := by
  classical
  obtain ⟨s, hs⟩ := Subgroup.isMulFG_iff.mp hB
  let S : Set (AlgebraicClosure K) :=
    (Polynomial.X ^ n - Polynomial.C (1 : K)).rootSet (AlgebraicClosure K) ∪
      ⋃ b : (s : Set Kˣ),
        (Polynomial.X ^ n - Polynomial.C (b.val : K)).rootSet (AlgebraicClosure K)
  have hS : S.Finite := (Polynomial.rootSet_finite _ _).union
    (Set.finite_iUnion fun b : (s : Set Kˣ) ↦ Polynomial.rootSet_finite _ _)
  let E := IntermediateField.adjoin K S
  have : Finite S := hS.to_subtype
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hμ : ∀ z : AlgebraicClosure K, z ^ n = 1 → z ∈ E := by
    intro z hz
    apply IntermediateField.subset_adjoin K S
    left
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero hn 1)]
    simp [hz]
  have hB : B ≤ kummerRadicands K n E := by
    rw [← hs, Subgroup.closure_le]
    intro b hb
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) (b : K)) hn
    have hxE : x ∈ E := by
      apply IntermediateField.subset_adjoin K S
      right
      apply Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero hn _)]
      simp [hx]
    exact ⟨⟨x, hxE⟩, Subtype.ext hx⟩
  have hLE : kummerExtension K n B ≤ E :=
    (kummerExtension_le_iff E).2 fun b _ hx ↦ root_mem_of_root hn E hμ (hB b.property) hx
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hLE).toLinearMap
    (IntermediateField.inclusion hLE).injective
theorem kummerExtension_normal_of_smul_mem {F : Type*} [Field F] [Algebra K F] [Normal K F]
    {D : Subgroup Fˣ} (hD : ∀ σ : F ≃ₐ[K] F, ∀ d ∈ D, σ • d ∈ D) :
    Normal K (kummerExtension F n D) := by
  change Normal K ((kummerExtension F n D).restrictScalars K)
  apply (IntermediateField.normal_iff_forall_map_le).2
  intro φ
  rw [IntermediateField.map_le_iff_le_comap]
  intro x hx
  change φ x ∈ (kummerExtension F n D).restrictScalars K
  rw [IntermediateField.mem_restrictScalars]
  rw [IntermediateField.mem_restrictScalars] at hx
  change x ∈ IntermediateField.adjoin F _ at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
      obtain ⟨d, hd⟩ := hx
      let σ := φ.restrictNormal' F
      have hσd : ((σ • d.val : Fˣ) : F) = σ (d.val : F) := by rfl
      have hroot : (φ x) ^ n = algebraMap F (AlgebraicClosure F) ((σ • d.val : Fˣ) : F) := by
        rw [← map_pow, hd, hσd]
        exact (φ.restrictNormal_commutes F (d.val : F)).symm
      exact root_mem_kummerExtension ⟨σ • d.val, hD σ d.val d.property⟩ hroot
  | algebraMap x =>
      have h := φ.restrictNormal_commutes F x
      rw [← h]
      exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
      simpa only [map_add] using IntermediateField.add_mem _ ihx ihy
  | inv x hx ihx =>
      simpa only [map_inv₀] using IntermediateField.inv_mem _ ihx
  | mul x y hx hy ihx ihy =>
      simpa only [map_mul] using IntermediateField.mul_mem _ ihx ihy
theorem kummerExtension_normal : Normal K (kummerExtension K n B) := by
  apply kummerExtension_normal_of_smul_mem (K := K) (F := K)
  intro σ d hd
  have hs : σ • d = d := Units.ext (σ.commutes (d : K))
  simpa only [hs] using hd
theorem kummerExtension_isGalois {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    IsGalois K (kummerExtension K n B) := by
  have : NeZero n := ⟨hn.ne'⟩
  have := hζ.neZero'
  have : Algebra.IsSeparable K (kummerExtension K n B) := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable K _).2
    rintro x ⟨b, hx⟩
    apply (Polynomial.separable_X_pow_sub_C (b.val : K) (NeZero.ne (n : K))
      b.val.ne_zero).of_dvd
    exact minpoly.dvd K x (by simp [hx])
  have := kummerExtension_normal (n := n) (B := B)
  exact ⟨⟩
private theorem automorphism_root_image {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) {b : K} {x : L} (hx : x ^ n = algebraMap K L b) (σ : Gal(L/K)) :
    ∃ i : ℕ, i < n ∧ σ x = algebraMap K L (ζ ^ i) * x := by
  apply exists_base_mul_of_pow_eq hζ hn
  rw [← map_pow, hx, σ.commutes]
theorem kummerExtension_aut_comm {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (σ τ : Gal((kummerExtension K n B)/K)) : σ * τ = τ * σ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerExtension_algHom_ext
  intro b y hy
  obtain ⟨i, _, hi⟩ := automorphism_root_image hζ hn hy σ
  obtain ⟨j, _, hj⟩ := automorphism_root_image hζ hn hy τ
  change σ (τ y) = τ (σ y)
  simp only [hi, hj, map_mul, AlgEquiv.commutes]
  ring
theorem kummerExtension_isAbelianGalois {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    IsAbelianGalois K (kummerExtension K n B) := by
  have := kummerExtension_isGalois (B := B) hζ hn
  have : IsMulCommutative Gal((kummerExtension K n B)/K) :=
    .of_comm (kummerExtension_aut_comm hζ hn)
  exact ⟨⟩
theorem kummerExtension_aut_pow {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (σ : Gal((kummerExtension K n B)/K)) : σ ^ n = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerExtension_algHom_ext
  intro b y hy
  obtain ⟨i, _, hi⟩ := automorphism_root_image hζ hn hy σ
  have hpow (m : ℕ) : (σ ^ m) y = algebraMap K _ ((ζ ^ i) ^ m) * y := by
    induction m with
    | zero => simp
    | succ m hm =>
      simp only [pow_succ, AlgEquiv.mul_apply, hi, map_mul, AlgEquiv.commutes, hm]
      ring
  change (σ ^ n) y = y
  rw [hpow, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one]
  simp
end SIC
end
end

section
noncomputable section
namespace SIC
variable (K : Type*) [Field K] (n : ℕ) (L : Type*) [Field L] [Algebra K L]
def kummerPow : Kˣ →* kummerRadicands K n L :=
  (powMonoidHom n).codRestrict _ fun a ↦
    ⟨algebraMap K L (a : K), by simp⟩
@[simp] theorem kummerPow_coe (a : Kˣ) : (kummerPow K n L a).val = a ^ n := rfl
variable {K L n} [NeZero n]
private def radicandRoot (a : kummerRadicands K n L) : Lˣ :=
  Units.mk0 a.property.choose (by
    intro hx
    apply a.val.ne_zero
    apply (algebraMap K L).injective
    simpa [hx, NeZero.ne n] using a.property.choose_spec.symm)
private theorem radicandRoot_pow (a : kummerRadicands K n L) :
    radicandRoot a ^ n = Units.map (algebraMap K L : K →* L) a.val := by
  exact Units.ext a.property.choose_spec
private theorem smul_unitsMap (σ : Gal(L/K)) (a : Kˣ) :
    σ • Units.map (algebraMap K L : K →* L) a =
      Units.map (algebraMap K L : K →* L) a := by
  exact Units.ext (σ.commutes a)
private def rootRatio (a : kummerRadicands K n L) (σ : Gal(L/K)) : rootsOfUnity n L :=
  ⟨σ • radicandRoot a / radicandRoot a, by
    rw [mem_rootsOfUnity, div_pow, ← smul_pow', radicandRoot_pow, smul_unitsMap, div_self']⟩
private def pairingValue {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : kummerRadicands K n L) (σ : Gal(L/K)) : rootsOfUnity n K :=
  (rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective
    ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).2 hζ⟩).symm (rootRatio a σ)
private theorem pairingValue_spec {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : kummerRadicands K n L) (σ : Gal(L/K)) :
    Units.map (algebraMap K L : K →* L) (pairingValue hζ a σ).val =
      σ • radicandRoot a / radicandRoot a := by
  apply Units.ext
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap K L).injective
    ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).2 hζ⟩ (rootRatio a σ)
private theorem pairingValue_spec_of_root {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : kummerRadicands K n L) (α : Lˣ)
    (hα : α ^ n = Units.map (algebraMap K L : K →* L) a.val) (σ : Gal(L/K)) :
    Units.map (algebraMap K L : K →* L) (pairingValue hζ a σ).val = σ • α / α := by
  rw [pairingValue_spec]
  have heq : ((radicandRoot a : Lˣ) : L) ^ n = (α : L) ^ n :=
    congrArg Units.val ((radicandRoot_pow a).trans hα.symm)
  obtain ⟨i, _, hi⟩ := exists_base_mul_of_pow_eq hζ (NeZero.pos n) heq
  apply Units.ext
  simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_coe]
  rw [hi, map_mul, σ.commutes]
  exact mul_div_mul_left _ _
    ((map_ne_zero (algebraMap K L)).2 (pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))))
private theorem pairingValue_mul_aut {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : kummerRadicands K n L) (σ τ : Gal(L/K)) :
    pairingValue hζ a (σ * τ) = pairingValue hζ a σ * pairingValue hζ a τ := by
  apply Subtype.ext
  apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
  simp only [Subgroup.coe_mul, map_mul, pairingValue_spec, mul_smul]
  have hτ := pairingValue_spec hζ a τ
  have hfixed := smul_unitsMap σ (pairingValue hζ a τ).val
  rw [hτ, smul_div'] at hfixed
  rw [← hfixed, mul_comm]
  exact (div_mul_div_cancel _ _ _).symm
def kummerPairing {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    kummerRadicands K n L →* (Gal(L/K) →* rootsOfUnity n K) where
  toFun a :=
    { toFun := pairingValue hζ a
      map_one' := by
        apply Subtype.ext
        apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
        simp [pairingValue_spec]
      map_mul' := pairingValue_mul_aut hζ a }
  map_one' := by
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
    have h := pairingValue_spec_of_root hζ 1 1 (by simp) σ
    simpa using h
  map_mul' a b := by
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
    have hα : (radicandRoot a * radicandRoot b) ^ n =
        Units.map (algebraMap K L : K →* L) (a * b).val := by
      simp [mul_pow, radicandRoot_pow]
    change Units.map (algebraMap K L : K →* L) (pairingValue hζ (a * b) σ).val =
      Units.map (algebraMap K L : K →* L)
        ((pairingValue hζ a σ).val * (pairingValue hζ b σ).val)
    rw [pairingValue_spec_of_root hζ (a * b) _ hα, map_mul,
      pairingValue_spec, pairingValue_spec, smul_mul', mul_div_mul_comm]
theorem kummerPairing_apply {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : kummerRadicands K n L) (α : Lˣ)
    (hα : α ^ n = Units.map (algebraMap K L : K →* L) a.val) (σ : Gal(L/K)) :
    Units.map (algebraMap K L : K →* L) ((kummerPairing hζ a σ).val) = σ • α / α :=
  pairingValue_spec_of_root hζ a α hα σ
variable [FiniteDimensional K L] [IsGalois K L]
theorem ker_kummerPairing {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (kummerPairing (L := L) hζ).ker = (kummerPow K n L).range := by
  apply Subgroup.ext
  intro a
  constructor
  · intro ha
    have hfixed : radicandRoot a ∈ FixedPoints.subgroup Gal(L/K) Lˣ := by
      rw [FixedPoints.mem_subgroup]
      intro σ
      have h := kummerPairing_apply hζ a (radicandRoot a) (radicandRoot_pow a) σ
      have htriv : kummerPairing hζ a σ = 1 := congrArg (fun f => f σ) ha
      rw [htriv, OneMemClass.coe_one, map_one] at h
      exact div_eq_one.mp h.symm
    rw [← range_unitsMap_algebraMap] at hfixed
    obtain ⟨b, hb⟩ := hfixed
    refine ⟨b, Subtype.ext ?_⟩
    apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
    simpa only [kummerPow_coe, map_pow, hb] using radicandRoot_pow a
  · rintro ⟨b, rfl⟩
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    apply Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective
    have h := kummerPairing_apply hζ (kummerPow K n L b)
      (Units.map (algebraMap K L : K →* L) b) (by simp) σ
    simpa only [smul_unitsMap, div_self', MonoidHom.one_apply, OneMemClass.coe_one,
      map_one] using h
theorem hasEnoughRootsOfUnity_exponent {G : Type*} [Monoid G] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hexp : ∀ g : G, g ^ n = 1) :
    HasEnoughRootsOfUnity K (Monoid.exponent G) := by
  have : HasEnoughRootsOfUnity K n := ⟨⟨ζ, hζ⟩, inferInstance⟩
  exact HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)
end SIC
end
end

section
noncomputable section
namespace SIC
variable {K : Type*} [Field K] {n : ℕ} {B : Subgroup Kˣ}
section ScalarTower
variable (L : Type*) [Field L] [Algebra K L] [Algebra L (kummerExtension K n B)]
  [IsScalarTower K L (kummerExtension K n B)]
private def generatorRadicands [NeZero n] :
    B →* kummerRadicands L n (kummerExtension K n B) :=
  ((Units.map (algebraMap K L : K →* L)).comp B.subtype).codRestrict _ fun b ↦ by
    obtain ⟨x, hx⟩ := exists_root_kummerExtension (NeZero.pos n) b
    exact ⟨x, hx.trans (IsScalarTower.algebraMap_apply K L _ _)⟩
private def generatorCharacters [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    B →* (Gal((kummerExtension K n B)/L) →* Lˣ) :=
  (MonoidHom.compHom (rootsOfUnity n L).subtype).comp
    ((kummerPairing (hζ.map_of_injective (algebraMap K L).injective)).comp
      (generatorRadicands L))
private theorem ker_generatorCharacters [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [FiniteDimensional L (kummerExtension K n B)] [IsGalois L (kummerExtension K n B)] :
    (generatorCharacters L (B := B) hζ).ker =
      (powMonoidHom n : Lˣ →* Lˣ).range.comap
        ((Units.map (algebraMap K L : K →* L)).comp B.subtype) := by
  have hinj : Function.Injective
      (MonoidHom.compHom (M := Gal((kummerExtension K n B)/L)) (rootsOfUnity n L).subtype) := by
    intro χ ψ h
    apply MonoidHom.ext
    intro σ
    exact Subtype.val_injective (DFunLike.congr_fun h σ)
  rw [generatorCharacters, MonoidHom.ker_comp_of_injective _ _ hinj,
    ← MonoidHom.comap_ker, ker_kummerPairing]
  ext b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
private theorem generatorCharacters_separate [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (σ : Gal((kummerExtension K n B)/L))
    (h : ∀ b : B, generatorCharacters L hζ b σ = 1) : σ = 1 := by
  apply AlgEquiv.restrictScalars_injective K
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerExtension_algHom_ext
  intro b x hx
  have hx0 : x ≠ 0 := by
    intro hx0
    apply b.val.ne_zero
    apply (algebraMap K (kummerExtension K n B)).injective
    simpa [hx0, NeZero.ne n] using hx.symm
  let α : (kummerExtension K n B)ˣ := Units.mk0 x hx0
  let a := generatorRadicands L (n := n) b
  have hα : α ^ n = Units.map (algebraMap L (kummerExtension K n B) :
      L →* kummerExtension K n B) a.val :=
    Units.ext (hx.trans (IsScalarTower.algebraMap_apply K L _ _))
  have hp := kummerPairing_apply (hζ.map_of_injective (algebraMap K L).injective) a α hα σ
  have hc : (kummerPairing (hζ.map_of_injective (algebraMap K L).injective) a σ).val = 1 := h b
  rw [hc, map_one] at hp
  exact congrArg Units.val (div_eq_one.mp hp.symm)
open scoped IsMulCommutative
private theorem relativeAut_pow {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (σ : Gal((kummerExtension K n B)/L)) : σ ^ n = 1 := by
  apply AlgEquiv.restrictScalars_injective K
  exact ((AlgEquiv.restrictScalarsHom K).map_pow σ n).trans
    (kummerExtension_aut_pow hζ hn (σ.restrictScalars K))
private theorem generatorCharacters_surjective [NeZero n]
    [FiniteDimensional L (kummerExtension K n B)]
    [IsAbelianGalois L (kummerExtension K n B)] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (generatorCharacters L (B := B) hζ) := by
  have : HasEnoughRootsOfUnity L (Monoid.exponent Gal((kummerExtension K n B)/L)) :=
    hasEnoughRootsOfUnity_exponent (hζ.map_of_injective (algebraMap K L).injective)
      (relativeAut_pow L hζ (NeZero.pos n))
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom Gal((kummerExtension K n B)/L) L
  have hbot : e.symm (OrderDual.toDual (generatorCharacters L (B := B) hζ).range) = ⊥ := by
    apply bot_unique
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply generatorCharacters_separate L hζ σ
    intro b
    exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff L _ σ).mp hσ
      _ ⟨b, rfl⟩
  exact MonoidHom.range_eq_top.mp (e.symm.injective (hbot.trans e.symm.map_bot.symm))
private theorem finrank_eq_card_quotient {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hB : B.FG) :
    Module.finrank L (kummerExtension K n B) =
      Nat.card (B ⧸ (powMonoidHom n : Lˣ →* Lˣ).range.comap
        ((Units.map (algebraMap K L : K →* L)).comp B.subtype)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : FiniteDimensional K (kummerExtension K n B) :=
    kummerExtension_finiteDimensional hn hB
  have := FiniteDimensional.right K L (kummerExtension K n B)
  have := kummerExtension_isAbelianGalois (B := B) hζ hn
  have := IsAbelianGalois.tower_top K L (kummerExtension K n B)
  have : HasEnoughRootsOfUnity L (Monoid.exponent Gal((kummerExtension K n B)/L)) :=
    hasEnoughRootsOfUnity_exponent (hζ.map_of_injective (algebraMap K L).injective)
      (relativeAut_pow L hζ hn)
  rw [← ker_generatorCharacters L hζ,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (generatorCharacters L (B := B) hζ) (generatorCharacters_surjective L hζ)).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, IsGalois.card_aut_eq_finrank]
end ScalarTower
theorem kummerExtension_finrank {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hB : B.FG) :
    Module.finrank K (kummerExtension K n B) =
      Nat.card (B ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.comap B.subtype)) := by
  simpa using finrank_eq_card_quotient K hζ hn hB
theorem kummerExtension_finrank_relative {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hB : B.FG)
    (L : IntermediateField K (kummerExtension K n B)) :
    Module.finrank L (kummerExtension K n B) =
      Nat.card (B ⧸ (kummerRadicands K n L).comap B.subtype) := by
  rw [finrank_eq_card_quotient L hζ hn hB]
  congr 2
  ext b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Units.val ha⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h
      apply b.val.ne_zero
      apply (algebraMap K L).injective
      simpa [h, hn.ne'] using ha.symm
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩
theorem kummerExtension_isCyclic_zpowers {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (b : Kˣ) :
    IsCyclic Gal((kummerExtension K n (Subgroup.zpowers b))/K) := by
  have : NeZero n := ⟨hn.ne'⟩
  let b' : Subgroup.zpowers b := ⟨b, Subgroup.mem_zpowers b⟩
  let χ := kummerPairing hζ (generatorRadicands K (n := n) b')
  apply isCyclic_of_injective χ
  apply (injective_iff_map_eq_one χ).mpr
  intro σ hσ
  apply generatorCharacters_separate K hζ σ
  intro c
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hc : c = b' ^ k := Subtype.ext hk.symm
  have hb : generatorCharacters K hζ b' σ = 1 := congrArg Subtype.val hσ
  rw [hc]
  change (generatorCharacters K hζ).flip σ (b' ^ k) = 1
  rw [map_zpow, show (generatorCharacters K hζ).flip σ b' = 1 from hb, one_zpow]
theorem kummerExtension_finrank_zpowers_dvd {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (b : Kˣ) :
    Module.finrank K (kummerExtension K n (Subgroup.zpowers b)) ∣ n := by
  have hB : (Subgroup.zpowers b).FG :=
    (Subgroup.fg_iff _).2 ⟨{b}, (Subgroup.zpowers_eq_closure b).symm, Set.finite_singleton _⟩
  let H := (powMonoidHom n : Kˣ →* Kˣ).range.comap (Subgroup.zpowers b).subtype
  have : IsCyclic (Subgroup.zpowers b ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  rw [kummerExtension_finrank hζ hn hB, ← IsCyclic.exponent_eq_card]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨y.val, rfl⟩
end SIC
end
end

section
open Polynomial
namespace SIC
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
private noncomputable def interp (g : ZMod p → k) : k[X] :=
  Lagrange.interpolate Finset.univ (fun u : ZMod p => (u.val : k)) g
private theorem cast_injective : Function.Injective (fun u : ZMod p => (u.val : k)) := by
  intro x y h
  apply ZMod.castHom_injective k
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using h
private theorem interp_eval (g : ZMod p → k) (u : ZMod p) :
    (interp g).eval (u.val : k) = g u := by
  exact Lagrange.eval_interpolate_at_node g ((by intro x _ y _ h; exact cast_injective h))
    (Finset.mem_univ u)
private theorem interp_natDegree_le (g : ZMod p → k) : (interp g).natDegree ≤ p - 1 := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa only [interp, Finset.card_univ, ZMod.card] using
    (Lagrange.degree_interpolate_le (s := Finset.univ)
      (v := fun u : ZMod p => (u.val : k)) g
      (by intro x _ y _ h; exact cast_injective h))
private theorem cast_sum_pow_lt (i : ℕ) (hi : i < p - 1) :
    ∑ u : ZMod p, (u.val : k) ^ i = 0 := by
  have hz : ∑ u : ZMod p, u ^ i = 0 := by
    apply FiniteField.sum_pow_lt_card_sub_one (ZMod p)
    simpa only [ZMod.card] using hi
  have := congrArg (ZMod.castHom (dvd_refl p) k) hz
  simpa only [map_sum, map_pow, map_zero, ZMod.castHom_apply, ZMod.cast_eq_val] using this
private theorem cast_sum_pow_top : ∑ u : ZMod p, (u.val : k) ^ (p - 1) = -1 := by
  classical
  have hp : 0 < p - 1 := by have := (Fact.out : Nat.Prime p).one_lt; omega
  calc
    ∑ u : ZMod p, (u.val : k) ^ (p - 1) =
        ∑ u ∈ (Finset.univ.erase (0 : ZMod p)), (1 : k) := by
      rw [← Finset.sum_erase_add Finset.univ (fun u : ZMod p => (u.val : k) ^ (p - 1))
        (Finset.mem_univ 0)]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_pow (Nat.ne_of_gt hp), add_zero]
      apply Finset.sum_congr rfl
      intro u hu
      have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
      calc
        (u.val : k) ^ (p - 1) =
            (ZMod.castHom (dvd_refl p) k) (u ^ (p - 1)) := by
          simp only [map_pow, ZMod.castHom_apply, ZMod.cast_eq_val]
        _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one hu0, map_one]
    _ = -1 := by
      simp [Finset.card_erase_of_mem, ZMod.card,
        Nat.cast_sub (show 1 ≤ p from (Fact.out : Nat.Prime p).one_lt.le)]
private theorem moment_at_degree (F : k[X]) (hd : F.natDegree ≤ p - 1) :
    ∑ u : ZMod p, F.eval (u.val : k) * (u.val : k) ^ (p - 1 - F.natDegree) =
      -F.leadingCoeff := by
  classical
  have hdp : F.natDegree < p := by
    have hp := (Fact.out : Nat.Prime p).one_lt
    omega
  have hterm (i : ℕ) (hi : i ∈ Finset.range p) :
      F.coeff i * (∑ u : ZMod p, (u.val : k) ^ (i + (p - 1 - F.natDegree))) =
        if i = F.natDegree then -F.leadingCoeff else 0 := by
    by_cases hil : i < F.natDegree
    · have he : i + (p - 1 - F.natDegree) < p - 1 := by omega
      rw [cast_sum_pow_lt (p := p) (k := k) _ he, mul_zero]
      simp only [ite_eq_right (Nat.ne_of_lt hil)]
    · by_cases hie : i = F.natDegree
      · subst i
        have he : F.natDegree + (p - 1 - F.natDegree) = p - 1 := by omega
        rw [he, Polynomial.coeff_natDegree, cast_sum_pow_top (p := p) (k := k)]
        simp
      · have hig : F.natDegree < i := by omega
        simp [hie, Polynomial.coeff_eq_zero_of_natDegree_lt hig]
  calc
    ∑ u : ZMod p, F.eval (u.val : k) * (u.val : k) ^ (p - 1 - F.natDegree) =
        ∑ u : ZMod p, ∑ i ∈ Finset.range p,
          F.coeff i * (u.val : k) ^ (i + (p - 1 - F.natDegree)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Polynomial.eval_eq_sum_range' hdp]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    _ = ∑ i ∈ Finset.range p,
          F.coeff i * (∑ u : ZMod p, (u.val : k) ^ (i + (p - 1 - F.natDegree))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = -F.leadingCoeff := by
      rw [Finset.sum_congr rfl hterm]
      simp [hdp]
private theorem interp_degree_of_moments (g : ZMod p → k)
    (hg : ∀ r : ℕ, 2 * r < p - 1 → ∑ u, g u * (u.val : k) ^ r = 0) :
    2 * (interp g).natDegree ≤ p - 1 := by
  by_contra h
  have hd := interp_natDegree_le g
  have hr : 2 * (p - 1 - (interp g).natDegree) < p - 1 := by omega
  have hsum : ∑ u : ZMod p,
      (interp g).eval (u.val : k) * (u.val : k) ^ (p - 1 - (interp g).natDegree) = 0 := by
    simpa only [interp_eval] using hg _ hr
  have hlead : -(interp g).leadingCoeff = 0 :=
    (moment_at_degree (interp g) hd).symm.trans hsum
  have hz : interp g = 0 := Polynomial.leadingCoeff_eq_zero.mp (neg_eq_zero.mp hlead)
  simp only [hz, Polynomial.natDegree_zero, mul_zero] at h
  have hp := (Fact.out : Nat.Prime p).one_lt
  omega
open scoped Classical in
theorem eq_zero_or_lt_two_mul_card_of_moments (g : ZMod p → k)
    (hg : ∀ r : ℕ, 2 * r < p - 1 → ∑ u, g u * (u.val : k) ^ r = 0) :
    g = 0 ∨ p < 2 * (Finset.univ.filter fun u => g u ≠ 0).card := by
  classical
  by_cases hF : interp g = 0
  · left
    funext u
    have hu := interp_eval g u
    change g u = 0
    simpa only [hF, Polynomial.eval_zero] using hu.symm
  · right
    let Z : Finset (ZMod p) := Finset.univ.filter fun u => g u = 0
    have hZ : Z.card ≤ (interp g).natDegree := by
      by_contra hn
      have hlt : (interp g).natDegree < Fintype.card Z := by
        simpa only [Fintype.card_coe] using (Nat.lt_of_not_ge hn)
      have hz : interp g = 0 :=
        Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (interp g)
          (f := fun u : Z => ((u.val : ZMod p).val : k))
          (fun a b hab => Subtype.ext (cast_injective hab))
          (fun u => by
            rw [interp_eval]
            exact (Finset.mem_filter.mp u.property).2)
          hlt
      exact hF hz
    have hsum := Finset.card_filter_add_card_filter_not (fun u : ZMod p => g u = 0)
      (s := Finset.univ)
    have htotal : Z.card + (Finset.univ.filter fun u : ZMod p => g u ≠ 0).card = p := by
      simpa only [Z, Finset.card_univ, ZMod.card] using hsum
    have hd := interp_degree_of_moments g hg
    have hp := (Fact.out : Nat.Prime p).one_lt
    omega
private theorem interp_ne_zero (g : ZMod p → k) (u : ZMod p) (hu : g u ≠ 0) :
    interp g ≠ 0 := by
  intro hF
  apply hu
  have he := interp_eval g u
  simpa only [hF, Polynomial.eval_zero] using he.symm
private theorem interp_mul_eq_one (g h : ZMod p → k) (hgh : ∀ u, g u * h u = 1)
    (hdegree : (interp g).natDegree + (interp h).natDegree < p) :
    interp g * interp h = 1 := by
  have hprod : (interp g * interp h).natDegree < p :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le hdegree
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ cast_injective
  · intro u
    simpa only [Polynomial.eval_mul, interp_eval, Polynomial.eval_one] using hgh u
  · simpa only [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _), ZMod.card] using hprod
private theorem constant_of_degree_sum_lt (g : ZMod p → k) (hg0 : ∀ u, g u ≠ 0)
    (hdegree : (interp g).natDegree +
      (interp fun u => (g u)⁻¹).natDegree < p) (u : ZMod p) :
    g u = g 0 := by
  have hprod := interp_mul_eq_one g (fun u => (g u)⁻¹)
    (fun u => mul_inv_cancel₀ (hg0 u)) hdegree
  have hF : interp g ≠ 0 := interp_ne_zero g 0 (hg0 0)
  have hG : interp (fun u => (g u)⁻¹) ≠ 0 :=
    interp_ne_zero _ 0 (inv_ne_zero (hg0 0))
  have hzero : (interp g).natDegree = 0 := by
    have hsum : (interp g).natDegree + (interp fun u => (g u)⁻¹).natDegree = 0 := by
      simpa only [Polynomial.natDegree_mul hF hG, Polynomial.natDegree_one] using
        congrArg Polynomial.natDegree hprod
    exact (Nat.add_eq_zero_iff.mp hsum).1
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero hzero
  calc
    g u = (interp g).eval (u.val : k) := (interp_eval g u).symm
    _ = (interp g).eval ((0 : ZMod p).val : k) := by rw [hconst]; simp
    _ = g 0 := interp_eval g 0
theorem eq_const_of_moments (g : ZMod p → k) (hg0 : ∀ u, g u ≠ 0)
    (hg : ∀ r : ℕ, 2 * r < p - 1 → ∑ u, g u * (u.val : k) ^ r = 0)
    (hginv : ∀ r : ℕ, 2 * r < p - 1 → ∑ u, (g u)⁻¹ * (u.val : k) ^ r = 0) (u : ZMod p) :
    g u = g 0 := by
  have hd := interp_degree_of_moments g hg
  have hdi := interp_degree_of_moments (fun u => (g u)⁻¹) hginv
  apply constant_of_degree_sum_lt g hg0
  have hp := (Fact.out : Nat.Prime p).one_lt
  omega
private theorem critical_moment_ne_zero (g : ZMod p → k) (hF : interp g ≠ 0) :
    (∑ u, g u * (u.val : k) ^ (p - 1 - (interp g).natDegree)) ≠ 0 := by
  have htest : (∑ u, g u * (u.val : k) ^ (p - 1 - (interp g).natDegree)) =
      -(interp g).leadingCoeff := by
    simpa only [interp_eval] using moment_at_degree (interp g) (interp_natDegree_le g)
  rw [htest]
  exact neg_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF)
private theorem degree_add_le_of_product_moments (A B : ZMod p → k)
    (hA0 : A 0 ≠ 0) (hB0 : B 0 ≠ 0)
    (h : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      (∑ u, A u * (u.val : k) ^ r₁) * (∑ u, B u * (u.val : k) ^ r₂) = 0) :
    (interp A).natDegree + (interp B).natDegree ≤ p - 1 := by
  by_contra hn
  have hdA := interp_natDegree_le A
  have hdB := interp_natDegree_le B
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hr : (p - 1 - (interp A).natDegree) +
      (p - 1 - (interp B).natDegree) < p - 1 := by omega
  have hzero := h _ _ hr
  exact (mul_ne_zero
    (critical_moment_ne_zero A (interp_ne_zero A 0 hA0))
    (critical_moment_ne_zero B (interp_ne_zero B 0 hB0))) hzero
theorem forall_eq_or_forall_eq_of_moments (A B : ZMod p → k) (hA0 : ∀ u, A u ≠ 0)
    (hB0 : ∀ u, B u ≠ 0)
    (h : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      (∑ u, A u * (u.val : k) ^ r₁) * (∑ u, B u * (u.val : k) ^ r₂) = 0)
    (hinv : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      (∑ u, (A u)⁻¹ * (u.val : k) ^ r₁) * (∑ u, (B u)⁻¹ * (u.val : k) ^ r₂) = 0) :
    (∀ u, A u = A 0) ∨ ∀ u, B u = B 0 := by
  have hd := degree_add_le_of_product_moments A B (hA0 0) (hB0 0) h
  have hdi := degree_add_le_of_product_moments
    (fun u => (A u)⁻¹) (fun u => (B u)⁻¹)
    (inv_ne_zero (hA0 0)) (inv_ne_zero (hB0 0)) hinv
  by_contra hn
  have hAn : ¬∀ u, A u = A 0 := fun ha => hn (Or.inl ha)
  have hBn : ¬∀ u, B u = B 0 := fun hb => hn (Or.inr hb)
  have hAm : p ≤ (interp A).natDegree +
      (interp fun u => (A u)⁻¹).natDegree := by
    by_contra hm
    exact hAn (fun u => constant_of_degree_sum_lt A hA0 (Nat.lt_of_not_ge hm) u)
  have hBm : p ≤ (interp B).natDegree +
      (interp fun u => (B u)⁻¹).natDegree := by
    by_contra hm
    exact hBn (fun u => constant_of_degree_sum_lt B hB0 (Nat.lt_of_not_ge hm) u)
  have hp := (Fact.out : Nat.Prime p).one_lt
  omega
end SIC
end
