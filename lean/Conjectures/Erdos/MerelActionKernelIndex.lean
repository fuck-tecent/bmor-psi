import Mathlib
import Conjectures.Erdos.MerelLevelFieldDegree

namespace KernelDegree

theorem fixed (K : Type) [Field K] [NumberField K] {A : Type 1}
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Equiv.Perm A)
    (hs : ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ L.fixingSubgroup ≤ ρ.ker) :
    let M := IntermediateField.fixedField ρ.ker
    FiniteDimensional K M ∧ IsGalois K M ∧ M.fixingSubgroup = ρ.ker ∧
      Module.finrank K M = ρ.ker.index := by
  intro M
  obtain ⟨L, hL, hle⟩ := hs
  have ho := Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen L)
  let H : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨ρ.ker, ρ.ker.isClosed_of_isOpen ho⟩
  have he : M.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hN : ρ.ker.Normal := MonoidHom.normal_ker ρ
  obtain ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M).mp
    (by rw [he]; exact ⟨ho, hN⟩)
  refine ⟨hfin, hgal, he, ?_⟩
  have hH : H.Normal := hN
  rw [← IsGalois.card_aut_eq_finrank K M, Subgroup.index_eq_card]
  exact Nat.card_congr (InfiniteGalois.normalAutEquivQuotient H).symm.toEquiv

theorem asVector (p r : ℕ) [Fact (Nat.Prime p)] (A : Type 1)
    [AddCommGroup A] [Finite A] [Module (ZMod p) A] (ha : Nat.card A = p^r) :
    Nonempty (A ≃+ (Fin r → ZMod p)) := by
  have hf : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have hr : Module.finrank (ZMod p) A = r := by
    apply Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
    exact (FiniteField.pow_finrank_eq_natCard p A).trans ha
  let b : Module.Basis (Fin r) (ZMod p) A := Module.finBasisOfFinrankEq (ZMod p) A hr
  exact ⟨b.equivFun.toAddEquiv⟩

theorem linear (p r : ℕ) [Fact (Nat.Prime p)] (A : Type 1) [AddCommGroup A] [Finite A]
    (ha : Nat.card A = p^r) (he : ∀ x : A, p • x = 0) :
    Nonempty (A ≃+ (Fin r → ZMod p)) := by
  let : Module (ZMod p) A := AddCommGroup.zmodModule he
  exact asVector p r A ha

theorem index_dvd {G : Type*} [Group G] {A : Type 1} [AddCommGroup A]
    {p r : ℕ} [Fact (Nat.Prime p)] (e : A ≃+ (Fin r → ZMod p))
    (ρ : G →* Equiv.Perm A) (ha : ∀ σ x y, ρ σ (x + y) = ρ σ x + ρ σ y) :
    ρ.ker.index ∣ Nat.card (Matrix.GeneralLinearGroup (Fin r) (ZMod p)) := by
  classical
  let V := Fin r → ZMod p
  let a (s : ρ.range) : A ≃+ A :=
    { s.val with
      map_add' := by
        obtain ⟨s,g,h⟩ := s
        change ρ g = s at h
        subst s
        exact ha g }
  let c (s : ρ.range) : V ≃+ V := e.symm.trans ((a s).trans e)
  let f : ρ.range →* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun s => { c s with map_smul' := ZMod.map_smul (c s) }
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      map_mul' := by
        intro s t
        apply LinearEquiv.ext
        intro x
        change e (s.val (t.val (e.symm x))) =
          e (s.val (e.symm (e (t.val (e.symm x)))))
        rw [e.symm_apply_apply] }
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx := DFunLike.congr_fun h (e x)
    change e (s.val (e.symm (e x))) = e (t.val (e.symm (e x))) at hx
    rw [e.symm_apply_apply] at hx
    exact e.injective hx
  let M : Matrix.GeneralLinearGroup (Fin r) (ZMod p) ≃* (V ≃ₗ[ZMod p] V) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V)
  rw [Subgroup.index_ker,Nat.card_congr M.toEquiv]
  exact Subgroup.card_dvd_of_injective f inj

end KernelDegree

theorem Conjectures.Erdos.MerelActionKernelIndex : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (p r : ℕ) [Fact (Nat.Prime p)], 1 ≤ r →
    ∀ (A : Type 1) [AddCommGroup A] [Finite A], Nat.card A = p^r →
    (∀ x : A, p • x = 0) →
    ∀ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Equiv.Perm A,
    (∀ σ x y, ρ σ (x + y) = ρ σ x + ρ σ y) →
    (∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ L.fixingSubgroup ≤ ρ.ker) →
    let M := IntermediateField.fixedField ρ.ker
    FiniteDimensional K M ∧ IsGalois K M ∧ M.fixingSubgroup = ρ.ker ∧
      Module.finrank K M ∣ ∏ j : Fin r, (p^r - p^j.val)) := by
  classical
  intro K _ _ p r hp hr A _ _ ha he ρ hρ hs M
  obtain ⟨hfin,hgal,hfix,hdeg⟩ := KernelDegree.fixed K ρ hs
  obtain ⟨e⟩ := KernelDegree.linear p r A ha he
  refine ⟨hfin,hgal,hfix,?_⟩
  rw [hdeg, ← Conjectures.Erdos.Ms15GlFqCardinalityAdelicCosetIndexAndZarhinMass.1 r p hr hp.out]
  exact KernelDegree.index_dvd e ρ hρ
