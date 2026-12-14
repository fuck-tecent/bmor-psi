import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part068TraceBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part074DiscriminantDegree
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part079TracePairing
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part082Eigenspaces

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.Curve.Hurwitz.Divisibility
section

/-!
# A divisibility test on a regular curve

We isolate a small bit of ideal theory needed to bound the poles in the
dual lattice. In a noetherian domain with principal cotangent spaces
at maximal ideals, localization at each such ideal makes divisibility
total. We package this to test `p ∣ x` on a curve using its opposite
quotient ideal. It suffices that all `s` with `x ∣ s * p` vanish on `p`.

This formulation avoids globally choosing uniformizers. Locally we use
Nakayama and standard DVR theory from
`Mathlib.RingTheory.DiscreteValuationRing.TFAE`.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

lemma isValuationRing [IsLocalRing A] {z : A}
    (hz : maximalIdeal A = Ideal.span {z} ⊔ maximalIdeal A ^ 2) :
    ValuationRing A := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 2 5).mpr
  refine ⟨z, le_antisymm ?_ (le_sup_left.trans hz.ge)⟩
  rw [pow_two] at hz
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson _) hz.le

/-- If `x ∣ s * p` only for `s` vanishing along `p`, then `p ∣ x`. -/
theorem dvd_of_colon
    (hA : ∀ m : Ideal A, m.IsMaximal → ∃ z ∈ m, m = Ideal.span {z} ⊔ m ^ 2)
    (p x : A) (h : ∀ s : A, x ∣ s * p → ∃ n : ℕ, p ∣ s ^ n) :
    p ∣ x := by
  apply Ideal.mem_span_singleton.mp
  refine Ideal.mem_of_localization_maximal fun m hm => ?_
  let B := Localization.AtPrime m
  let f := algebraMap A B
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  change f p ∣ f x
  have : ValuationRing B := by
    obtain ⟨z, -, hz⟩ := hA m hm
    apply isValuationRing (z := f z)
    simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal] using congrArg (Ideal.map (algebraMap A B)) hz
  rcases ValuationRing.dvd_total (f p) (f x) with d | d
  · exact d
  have hmem : f p ∈ Ideal.map f (Ideal.span {x}) := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨s, hs, hs'⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl B _ p).mp hmem
  obtain ⟨n, hn⟩ := h s (Ideal.mem_span_singleton.mp hs')
  exact (map_dvd f hn).trans (IsLocalization.map_units B
    (⟨_, m.primeCompl.pow_mem hs n⟩ : m.primeCompl)).dvd

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local

end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.Semisimplicity
section

/-!
# Regularity and simple poles

Let `p=X-a`. We must exclude a dual element whose product with `p`
is not in the trace lattice, but whose product with `p²` is. In fact
if this latter product is given by `x ∈ A`, then `x` is divisible by
`p`. To see this by `dvd_of_colon`, just check that every element `s`
with `x` dividing `p*s` vanishes on the fiber. Indeed, `p*s` pairs
into `(p²)` with everything, so `s` pairs into `(p)` with everything,
as required.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CharZero k]
  [CommRing A] [IsDomain A] [Algebra k[X] A]
  [Module.Free k[X] A] [Module.Finite k[X] A]

lemma exists_smul_of_traceForm_eq (h : HasCyclicCotangentSpaces A) (a : k) (x : A)
    (l : Dual k[X] A)
    (hx : Algebra.traceForm k[X] A x = (X - C a) • (X - C a) • l) :
    ∃ y, x = (X - C a) • y := by
  have := IsNoetherianRing.of_finite k[X] A
  simp_rw [Algebra.smul_def]
  refine dvd_of_colon h (algebraMap k[X] A (X - C a)) x ?_
  rintro s ⟨b, hb⟩
  rw [mul_comm, ← Algebra.smul_def] at hb
  refine (trace_test a s).mp fun z => ?_
  have hval := DFunLike.congr_fun hx (b * z)
  change (Algebra.trace k[X] A) (x * (b * z)) =
    (X - C a) * ((X - C a) * l (b * z)) at hval
  rw [← mul_assoc, ← hb, smul_mul_assoc, map_smul, smul_eq_mul] at hval
  exact ⟨l (b * z), mul_left_cancel₀ (X_sub_C_ne_zero _) hval⟩

lemma kill_first (h : HasCyclicCotangentSpaces A) (a : k) (c : Coker k A)
    (hc : (X - C a) • (X - C a) • c = 0) :
    (X - C a) • c = 0 := by
  let f := Algebra.traceForm k[X] A
  obtain ⟨l, rfl⟩ := f.range.mkQ_surjective c
  rw [← map_smul, ← map_smul] at hc
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hc
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, rfl⟩ := exists_smul_of_traceForm_eq h a x l hx
  rw [map_smul] at hx
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨y, smul_right_injective _ (X_sub_C_ne_zero _) hx⟩

theorem gen_eq (h : HasCyclicCotangentSpaces A) (a : k) :
    (T k A).maxGenEigenspace a = (T k A).eigenspace a := by
  refine le_antisymm (fun c hc => ?_) End.eigenspace_le_maxGenEigenspace
  rcases (End.mem_maxGenEigenspace _ _ _).mp hc with ⟨n, hn⟩
  rw [End.mem_eigenspace_iff]
  suffices (T k A - a • 1) c = 0 from sub_eq_zero.mp this
  clear hc
  induction n generalizing c with
  | zero =>
    have : c = 0 := by simpa using hn
    rw [this, map_zero]
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have h2 := ih _ hn
    rw [T_sub_smul_one, T_sub_smul_one] at h2
    rw [T_sub_smul_one]
    exact kill_first h a _ h2

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local

end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.LocalBound
section

/-!
# Local trace count
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

theorem fiber_defect_bound : FiberDefectBound := by
  intro k A _ _ _ _ _ _ _ _ _ _ N h hN
  classical
  have := finite_coker k A
  let m := (LinearMap.charpoly (T k A)).roots
  have hd (a : k) : (fiber A a).ncard + m.count a = N := by
    rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, gen_eq h]
    exact (single_mode A a).2.trans hN
  have hc : m.card = finrank k (Coker k A) :=
    IsAlgClosed.card_roots_eq_natDegree.trans (LinearMap.charpoly_natDegree _)
  refine ⟨⟨fun a => (single_mode A a).1, fun a => Nat.le.intro (hd a), ?_⟩,
    inferInstance, m.toFinset, ?_⟩
  · exact m.toFinset.eventually_cofinite_notMem.mono fun a ha => by
      simpa [Multiset.count_eq_zero.mpr (show a ∉ m by simpa using ha)] using hd a
  · rw [← hc, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_le_sum fun a _ => Nat.le_sub_of_add_le' (hd a).le

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local

end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.AffineBound
section

/-!
# Affine Hurwitz bound
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

theorem affine_hurwitz_bound : AffineHurwitzBound :=
  hurwitz_of_fiberDefects Local.fiber_defect_bound

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
