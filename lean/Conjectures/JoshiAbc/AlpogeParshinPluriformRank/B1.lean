import Mathlib

open scoped NumberField nonZeroDivisors

namespace PluriRank

noncomputable section

theorem B1_exists {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M : Submodule (𝓞 E) V) (y : V) (hy : y ∈ Submodule.span E (M : Set V)) :
    ∃ s ∈ (𝓞 E)⁰, s • y ∈ M := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_mem _, by simpa using hx⟩
  | zero => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    have e1 : (s * t) • x = t • (s • x) := by rw [mul_comm, mul_smul]
    have e2 : (s * t) • y = s • (t • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact add_mem (M.smul_mem t hsx) (M.smul_mem s hty)
  | smul a x _ hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨p, hp⟩ := IsLocalization.surj (𝓞 E)⁰ a
    refine ⟨(p.2 : 𝓞 E) * s, mul_mem p.2.2 hs, ?_⟩
    have key : ((p.2 : 𝓞 E) * s) • (a • x) = p.1 • (s • x) := by
      rw [← algebraMap_smul E ((p.2 : 𝓞 E) * s), ← algebraMap_smul E s, ← algebraMap_smul E p.1,
        smul_smul, smul_smul]
      congr 1
      rw [map_mul, ← hp]
      ring
    rw [key]
    exact M.smul_mem _ hsx

theorem B1_rank {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
    [Module (NumberField.RingOfIntegers E) V] [IsScalarTower (NumberField.RingOfIntegers E) E V]
    (M : Submodule (NumberField.RingOfIntegers E) V) (hM : Module.Finite (NumberField.RingOfIntegers E) M) :
    Module.finrank (NumberField.RingOfIntegers E) M = Module.finrank E (Submodule.span E (M : Set V)) := by
  clear hM
  set N := Submodule.span E (M : Set V)
  have hle : ∀ m : M, (m : V) ∈ N := fun m => Submodule.subset_span m.2
  let f : M →ₗ[𝓞 E] N :=
    { toFun := fun m => ⟨m, hle m⟩
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl }
  have hf : ∀ m : M, ((f m : N) : V) = m := fun m => rfl
  have : IsLocalizedModule (𝓞 E)⁰ f :=
    { map_units := by
        intro x
        rw [Module.End.isUnit_iff]
        have hx : algebraMap (𝓞 E) E x ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors x.2
        have h : ∀ n : N, (algebraMap (𝓞 E) (Module.End (𝓞 E) N) x) n
            = (algebraMap (𝓞 E) E x) • n := fun n => by
          rw [Module.algebraMap_end_apply, algebraMap_smul]
        constructor
        · intro a b hab
          rw [h, h] at hab
          exact smul_right_injective _ hx hab
        · intro n
          exact ⟨(algebraMap (𝓞 E) E x)⁻¹ • n, by rw [h, smul_smul, mul_inv_cancel₀ hx, one_smul]⟩
      surj := by
        intro y
        obtain ⟨s, hs, hsy⟩ := B1_exists M (y : V) y.2
        exact ⟨(⟨s • (y : V), hsy⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := by
        intro x₁ x₂ h
        refine ⟨1, ?_⟩
        rw [one_smul, one_smul]
        exact Subtype.ext (by rw [← hf x₁, ← hf x₂, h]) }
  rw [IsLocalization.finrank_eq E (𝓞 E)⁰ le_rfl]
  exact (IsLocalizedModule.finrank_eq (𝓞 E)⁰ f le_rfl).symm

end

end PluriRank
