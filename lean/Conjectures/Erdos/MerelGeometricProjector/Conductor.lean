import Mathlib

namespace MGPAuxMerelAffine

open scoped nonZeroDivisors

variable (P A : Type) [CommRing P] [IsDomain P] [CommRing A] [IsDomain A]

lemma conductor_aux [Algebra P A] [FaithfulSMul P A] [Module.IsTorsionFree P A]
    [Module.Finite P A] [IsNoetherianRing P] [IsIntegrallyClosed P] [CharZero P] :
    ∃ s : A⁰, ∀ x : FractionRing A, IsIntegral A x →
      ∃ a : A, algebraMap A (FractionRing A) a = (s : A) • x := by
  classical
  let L := FractionRing A
  let F := FractionRing P
  let B := integralClosure P L
  let _ : Algebra F L := FractionRing.liftAlgebra (R := P) (K := L)
  have _ : Module.Finite P B := IsIntegralClosure.finite P F L B
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin (R := P) (M := B)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰
    (fun i => (f i : L))
  refine ⟨s,fun x hx => ?_⟩
  have he : x ∈ B := isIntegral_trans x hx
  let z : B := ⟨x,he⟩
  have hz : z ∈ Submodule.span P (Set.range f) := by rw [hf]; exact Submodule.mem_top
  change IsLocalization.IsInteger A ((s : A) • (z : L))
  refine Submodule.span_induction
    (p := fun (y : B) _ => IsLocalization.IsInteger A ((s : A) • (y : L))) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    exact hs i
  · change IsLocalization.IsInteger A ((s : A) • (0 : L))
    rw [smul_zero]
    exact IsLocalization.isInteger_zero
  · intro y w _ _ hy hw
    change IsLocalization.IsInteger A ((s : A) • ((y : L) + (w : L)))
    rw [smul_add]
    exact IsLocalization.isInteger_add hy hw
  · intro r y _ hy
    change IsLocalization.IsInteger A ((s : A) • (r • (y : L)))
    rw [smul_comm,← IsScalarTower.algebraMap_smul A]
    exact IsLocalization.isInteger_smul hy

lemma conductor (k : Type) [Field k] [CharZero k] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ s : A⁰, ∀ x : FractionRing A, IsIntegral A x →
      ∃ a : A, algebraMap A (FractionRing A) a = (s : A) • x := by
  obtain ⟨n,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have _ : Module.Finite R A := hfin
  have _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have _ : Module.IsTorsionFree R A := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r a h
    rw [Algebra.smul_def,mul_eq_zero] at h
    exact h.imp_left (map_eq_zero_iff (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)).mp
  exact conductor_aux R A

end MGPAuxMerelAffine
