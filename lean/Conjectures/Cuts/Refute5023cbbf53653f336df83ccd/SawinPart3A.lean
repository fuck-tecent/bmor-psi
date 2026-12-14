import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/


section
/-! Minimal free covers over a finite 2-group algebra, constructed by
taking a basis of the invariant part of the dual. -/
noncomputable section
namespace SawinGS
open Module LinearMap
abbrev K := ZMod 2
abbrev RingOf (G : Type) [Group G] := MonoidAlgebra K G

variable {G : Type} [Group G]
def aug (G : Type) [Group G] : RingOf G →ₐ[K] K := MonoidAlgebra.lift K K G 1

theorem aug_of (g : G) : aug G (MonoidAlgebra.of K G g) = 1 := by
  rw [aug,MonoidAlgebra.lift_of]; rfl

variable (G) (V : Type) [AddCommGroup V] [Module K V] [Module (RingOf G) V]

def invariantDual : Submodule K (Dual K V) :=
  { carrier := {φ | ∀ (a : RingOf G) (x : V), φ (a • x) = aug G a * φ x}, add_mem' := by
      intro f g hf hg a x
      simp only [LinearMap.add_apply,hf a x,hg a x,mul_add]
    zero_mem' := by intro a x; simp
    smul_mem' := by
      intro b φ h a x
      simp only [LinearMap.smul_apply, smul_eq_mul, h a x]
      ring }

variable {G V} [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]

theorem invariant_iff (φ : Dual K V) :
    φ ∈ invariantDual G V ↔ ∀ (g : G) (x : V), φ (MonoidAlgebra.of K G g • x) = φ x := by
  constructor
  · intro h g x
    rw [h,aug_of,one_mul]
  intro h a x
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h,aug_of,one_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_mul]
  | smul c a ha => rw [smul_assoc,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

variable [FiniteDimensional K V]

theorem invariant_separator (pgroup : IsPGroup 2 G) (U : Submodule (RingOf G) V) (proper : U ≠ ⊤) :
    ∃ φ : invariantDual G V, φ ≠ 0 ∧ ∀ x ∈ U, φ.val x = 0 := by
  classical
  let W := U.restrictScalars K
  let D := W.dualAnnihilator
  have proper' : W ≠ ⊤ := fun h => proper (top_unique fun x _ =>
    show x ∈ W from h.symm ▸ (show x ∈ (⊤ : Submodule K V) from trivial))
  have dim : 0 < finrank K D := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper')
    rw [finrank_top] at h
    have eq : finrank K W + finrank K D = finrank K V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  have card : Nat.card D = 2 ^ finrank K D := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  letI : Finite D := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  let act (g : G) (φ : D) : D :=
    ⟨{ toFun := fun x => φ.val (MonoidAlgebra.of K G g⁻¹ • x)
       map_add' := by intros; rw [smul_add,map_add]
       map_smul' := by
         intro c x
         rw [← smul_comm c, map_smul]; rfl },
     by
       apply (Submodule.mem_dualAnnihilator _).mpr
       intro x hx
       exact (Submodule.mem_dualAnnihilator _).mp φ.property _ (U.smul_mem _ hx)⟩
  letI : MulAction G D :=
    { smul := act
      one_smul := by
        intro φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (1:G)⁻¹ • x) = φ.val x
        rw [inv_one,map_one,one_smul]
      mul_smul := by
        intro g h φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (g*h)⁻¹ • x) =
          φ.val (MonoidAlgebra.of K G h⁻¹ • MonoidAlgebra.of K G g⁻¹ • x)
        rw [mul_inv_rev,map_mul,mul_smul] }
  have hz : (0:D) ∈ MulAction.fixedPoints G D := by
    intro g
    apply Subtype.ext
    ext x
    rfl
  obtain ⟨φ,hfix,ne⟩ := pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (by rw [card]; exact dvd_pow_self _ dim.ne') hz
  have hφ : φ.val ∈ invariantDual G V := by
    apply (invariant_iff _).mpr
    intro g x
    have eq := congrArg (fun t : D => t.val x) (hfix g⁻¹)
    change φ.val (MonoidAlgebra.of K G (g⁻¹)⁻¹ • x) = φ.val x at eq
    rwa [inv_inv] at eq
  refine ⟨⟨φ.val,hφ⟩, fun h => ne (Subtype.ext ?_),
    fun x hx => (Submodule.mem_dualAnnihilator _).mp φ.property x hx⟩
  exact (congrArg Subtype.val h).symm

end SawinGS

end
end

section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] (V : Type) [AddCommGroup V] [Module K V]
  [Module (RingOf G) V] [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]
  [FiniteDimensional K V]

theorem free_cover (pgroup : IsPGroup 2 G) :
    ∃ f : (Fin (finrank K (invariantDual G V)) → RingOf G) →ₗ[RingOf G] V,
      Function.Surjective f ∧ ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
  classical
  let D := invariantDual G V
  let d := finrank K D
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module.Free K D := by
    letI : DivisionRing (ZMod 2) := (ZMod.instField 2).toDivisionRing
    exact Module.Free.of_divisionRing K D
  let b := Module.finBasis K D
  have vectors (i : Fin d) : ∃ v : V, ∀ φ : D, φ.val v = b.repr φ i := by
    obtain ⟨ψ,hψ⟩ := (Subspace.dualRestrict_surjective (W := D)) (b.coord i)
    obtain ⟨v,hv⟩ := (Module.evalEquiv K V).surjective ψ
    refine ⟨v,fun φ => ?_⟩
    rw [← hv] at hψ
    exact LinearMap.congr_fun hψ φ
  choose v hv using vectors
  let f := Fintype.linearCombination (RingOf G) v
  refine ⟨f, LinearMap.range_eq_top.mp ?_, ?_⟩
  · by_contra bad
    obtain ⟨φ,nz,van⟩ := invariant_separator pgroup f.range bad
    apply nz
    apply b.ext_elem
    intro i
    rw [← hv i, map_zero, Finsupp.zero_apply]
    apply van
    exact ⟨Pi.single i 1, by simp [f, Fintype.linearCombination_apply_single]⟩
  · intro x hx i
    have eq := congrArg (b i).val (LinearMap.mem_ker.mp hx)
    rw [map_zero, show f x = ∑ j, x j • v j from Fintype.linearCombination_apply _ _ _, map_sum] at eq
    have term (j : Fin d) : (b i).val (x j • v j) = aug G (x j) * (b.repr (b i)) j := by
      rw [(b i).property, hv]
    simp only [term, Module.Basis.repr_self, Finsupp.single_apply] at eq
    simpa using eq

end SawinGS
end
