import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms
-- Copyright OpenAI. Apache-2.0. Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Combined the corollary proofs for version 4.36 using the verified B14 module.

-- Copyright OpenAI. Apache-2.0, see LICENSE.
-- Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Combined selected results with the version 4.36 p-adic modules and revised the proof scripts.

noncomputable section
 

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial
 
def Relations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z}

 
def MeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

 
def FourExponentials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j))

end OAI.NumberTheory.Transcendence.PadicLogarithms
end

noncomputable section
 

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

variable {p : ℕ} [Fact p.Prime]

 
def logs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ PadicComplex.log a = x}

 
abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)

 
def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x

end OAI.NumberTheory.Transcendence.PadicLogarithms
end

noncomputable section
 

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex

variable {p : ℕ} [Fact p.Prime]

local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

 
lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective

private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]

private abbrev divByInt (A : Type*) [AddCommGroup A] [Module ℚ A] : DivisibleBy A ℤ where
  div a n := (n : ℚ)⁻¹ • a
  div_zero := by simp
  div_cancel {n} a hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)

end OAI.NumberTheory.Transcendence.PadicLogarithms
end

-- Copyright OpenAI. Apache-2.0, see LICENSE.
-- Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Combined selected results with the version 4.36 p-adic modules and revised the proof scripts.

section

 

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex Classical
variable {p : ℕ} [Fact p.Prime]
 
lemma four_logs (hs : Specialization) {a b c d : ℂ_[p]}
    (ha : a ∈ logs p) (hb : b ∈ logs p) (hc : c ∈ logs p) (hd : d ∈ logs p)
    (h : a*d = b*c) :
    b ∈ Submodule.span ℚ {a} ∨ c ∈ Submodule.span ℚ {a} := by
  let S := Submodule.span ℚ {a}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap (.id _) f.toAddMonoidHom
    (fun x hx => by rw [show x = 0 from hx, map_zero])
  have spec (x : ℂ_[p]) (hx : x ∈ logs p) :
      f x = φ ⟨x, Algebra.subset_adjoin hx⟩ :=
    (hφ x hx).symm
  have h' : f a * f d = f b * f c := by
    rw [spec _ ha, spec _ hb, spec _ hc, spec _ hd, ← map_mul, ← map_mul]
    exact congrArg φ (Subtype.ext h)
  rw [(hf a).mpr (Submodule.mem_span_singleton_self a), zero_mul, eq_comm,
    mul_eq_zero, hf, hf] at h'
  exact h'

theorem FourExponentials.assemblyStep : Specialization → FourExponentials := by
  intro hs p hp x y hx hy hsmall
  by_contra hn
  have hall (i j : Fin 2) : x i * y j ∈ logs p :=
    ⟨_, exp_ne_zero (hsmall i j), by_contra (fun h => hn ⟨i,j,h⟩), log_exp (hsmall i j)⟩
  have h := four_logs hs (hall 1 1) (hall 0 1) (hall 1 0) (hall 0 0) (by ring)
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton] at h
  rcases h with ⟨q,hq⟩ | ⟨q,hq⟩
  · refine (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1) ?_)
    simpa only [Algebra.smul_def, mul_assoc] using hq
  · refine (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1) ?_)
    rw [Algebra.smul_def] at hq ⊢
    rwa [mul_left_comm]

end OAI.NumberTheory.Transcendence.PadicLogarithms

end
end

open OAI.NumberTheory.Transcendence.PadicLogarithms

theorem Conjectures.Goldbach.OaiDec12B15Fourexponentials : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
        LinearIndependent ℚ x → LinearIndependent ℚ y →
        (∀ i j, ‖x i * y j‖ < ((p : ℝ) ^ (-1 / ((p : ℝ) - 1)))) →
        ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j))) := by
  exact FourExponentials.assemblyStep (Specialization.assemblyStep Independence.assembled)
