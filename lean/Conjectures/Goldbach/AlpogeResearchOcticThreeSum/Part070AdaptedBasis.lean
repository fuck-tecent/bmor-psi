import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.Filter.AtTopBot.Finite
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part068TraceBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.Curve.Hurwitz.PolynomialModule
section

/-!
# Finiteness and freeness
-/

section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

namespace DegreeFiltration

variable (h : DegreeFiltration V N g)
include h

lemma eventually_mem (x : A) : ∀ᶠ i in atTop, x ∈ V i := by
  obtain ⟨j, hj⟩ := h.exhaustive x
  exact eventually_atTop.mpr ⟨j, fun _ hi ↦ h.mono hi hj⟩

lemma pow_mem {i : ℕ} {x : A} (hx : x ∈ V i) (m : ℕ) :
    x ^ m ∈ V (i * m) := by
  induction m with
  | zero => simpa using h.one
  | succ m ih => simpa only [pow_succ, Nat.mul_succ] using h.mul ih hx

variable [IsScalarTower k k[X] A]

lemma of_degree {d} {p : k[X]} (hp : p.natDegree ≤ d) : algebraMap k[X] A p ∈ V d := by
  classical
  suffices H : degreeLE k d ≤
      (V d).comap (IsScalarTower.toAlgHom k k[X] A).toLinearMap from
    H (mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp))
  rw [degreeLE_eq_span_X_pow, Submodule.span_le]
  rintro _ hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  have hi' := Finset.mem_range.mp hi
  change algebraMap k[X] A (X ^ i) ∈ V d
  rw [map_pow]
  exact h.mono (show 1 * i ≤ d by omega) (h.pow_mem h.variable_mem i)

lemma of_smul {i d} {p : k[X]} {x : A} (hp : p.natDegree ≤ d) (hx : x ∈ V i) :
    p • x ∈ V (d + i) := by
  rw [Algebra.smul_def]
  exact h.mul (h.of_degree hp) hx

lemma moduleFinite : Module.Finite k[X] A := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h.generation
  let M := Submodule.span k[X] (V s : Set A)
  have hgen : M = ⊤ := by
    refine eq_top_iff.mpr fun x hx ↦ ?_
    clear hx
    obtain ⟨i, hi, hx⟩ := ((eventually_ge_atTop s).and (h.eventually_mem x)).exists
    induction i, hi using Nat.le_induction generalizing x with
    | base => exact Submodule.subset_span hx
    | succ i hi ih =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def]
      exact M.add_mem (ih y hy) (M.smul_mem _ (ih z hz))
  constructor
  rw [← hgen]
  exact (Module.Finite.iff_fg.mp (h.finite s)).span

omit [IsScalarTower k k[X] A] in
lemma transcendental [IsDomain A] [IsAlgClosed k] : Transcendental k (parameter k A) := by
  rintro ⟨p, hp, he⟩
  obtain ⟨c, hc⟩ : parameter k A ∈ (algebraMap k A).range :=
    (IsAlgClosed.splits p).mem_range_of_isRoot hp (by simpa only [IsRoot, eval_map_algebraMap] using he)
  -- Scalar parameter would force V to stabilize.
  obtain ⟨i, hi⟩ := eventually_atTop.mp (h.generation.and h.hilbert)
  obtain ⟨gen, hilb⟩ := hi i le_rfl
  have H : V (i + 1) = V i := by
    refine le_antisymm (fun x hx ↦ ?_) (h.mono (Nat.le_succ _))
    obtain ⟨y, hy, z, hz, rfl⟩ := gen x hx
    rw [← hc, ← Algebra.smul_def]
    exact (V i).add_mem hy ((V i).smul_mem c hz)
  have hilb' := (hi (i + 1) (Nat.le_succ i)).2
  rw [H, Nat.mul_succ] at hilb'
  have := h.positive
  omega

lemma moduleFree [IsDomain A] [IsAlgClosed k] : Module.Free k[X] A := by
  have := h.moduleFinite
  rw [free_iff_isTorsionFree, isTorsionFree_iff_algebraMap_injective]
  change Function.Injective (IsScalarTower.toAlgHom k k[X] A)
  rw [show IsScalarTower.toAlgHom k k[X] A = aeval (parameter k A) by ext; simp [parameter]]
  exact transcendental_iff_injective.mp h.transcendental

end DegreeFiltration
end OAI.NumberTheory.ABC.Curve.Hurwitz

end
end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.Growth
section

/-!
# The growth filtration on the dual

Degree here means growth relative to the original filtration, regardless
of any choice of basis.
-/

section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

/-- Dual form of degree ≤ d. -/
def Growth (V : ℕ → Submodule k A) (f : Dual k[X] A) (d : ℕ) : Prop :=
  ∀ i, ∀ x ∈ V i, (f x).natDegree ≤ i + d

variable [IsScalarTower k k[X] A]

/-- A single high enough step of the filtration detects growth. -/
lemma DegreeFiltration.growth_test (h : DegreeFiltration V N g) :
    ∀ᶠ s in atTop, ∀ (f : Dual k[X] A) (d : ℕ),
      (∀ x ∈ V s, (f x).natDegree ≤ s + d) → Growth V f d := by
  filter_upwards [eventually_forall_ge_atTop.mpr h.generation] with s hs
  intro f d hf i
  rcases le_total s i with hi | hi
  · induction i, hi using Nat.le_induction with
    | base => exact hf
    | succ i hi ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul]
      refine natDegree_add_le_of_degree_le ((ih y hy).trans (by omega)) ?_
      exact (natDegree_mul_le_of_le natDegree_X_le (ih z hz)).trans (by omega)
  · intro x hx
    by_cases H : f x = 0
    · simp [H]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have E := hf _ (h.of_smul (natDegree_X_pow_le n) hx)
    rw [map_smul, smul_eq_mul, natDegree_X_pow_mul _ H] at E
    omega

/-- Every dual form has bounded growth. -/
lemma DegreeFiltration.growth (h : DegreeFiltration V N g) (f : Dual k[X] A) :
    ∀ᶠ d in atTop, Growth V f d := by
  obtain ⟨s, hs⟩ := h.growth_test.exists
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (h.finite s)
  have hev : ∀ᶠ d in atTop, ∀ x ∈ S, (f x).natDegree ≤ d :=
    (eventually_all_finite S.finite_toSet).mpr fun _ _ ↦ eventually_ge_atTop _
  filter_upwards [hev] with d hd
  suffices H : V s ≤ (degreeLE k d).comap (f.restrictScalars k) by
    refine hs f d fun x hx ↦ le_trans ?_ (Nat.le_add_left d s)
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (H hx))
  rw [← hS, Submodule.span_le]
  exact fun x hx ↦ mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd x hx))

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.Rank
section

/-!
# Rank equals degree

Compare the filtration to the standard blocks in any basis. Since
individual coordinates have bounded growth, we get a sandwich up to
constant shifts, hence the leading coefficients of the dimension formulas
must agree.
-/

noncomputable section
section

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k I : Type*} [Field k]

section Block

variable {M : Type*} [AddCommGroup M] [Module k M] (e : M ≃ₗ[k] I → k[X])

/-- All coordinates in a degree interval starting at zero. -/
def block (d : ℕ) : Submodule k M :=
  (Submodule.pi Set.univ fun _ ↦ degreeLT k (d + 1)).comap e.toLinearMap

lemma mem_block {d} {x : M} :
    x ∈ block e d ↔ ∀ i, (e x i).natDegree ≤ d := by
  simp [block, Submodule.mem_pi, degreeLT_succ_eq_degreeLE,
    mem_degreeLE, natDegree_le_iff_degree_le]

private def blockEquiv (d : ℕ) :
    block e d ≃ₗ[k] (I → Fin (d + 1) → k) := by
  let S := degreeLT k (d + 1)
  let f : (Submodule.pi Set.univ fun _ : I ↦ S) ≃ₗ[k] (I → S) := {
    toEquiv := Equiv.Set.univPi (fun _ ↦ (S : Set k[X]))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact ((e.ofSubmodule' _).trans f).trans (.piCongrRight fun _ ↦ degreeLTEquiv ..)

instance [Finite I] (d : ℕ) : Module.Finite k (block e d) :=
  Module.Finite.equiv (blockEquiv e d).symm

lemma finrank_block [Fintype I] (d : ℕ) :
    finrank k (block e d) = Fintype.card I * (d + 1) := by
  rw [(blockEquiv e d).finrank_eq, finrank_pi_fintype]
  simp

end Block

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

lemma DegreeFiltration.bounded (h : DegreeFiltration V N g) [Finite I] (b : Basis I k[X] A) :
    ∀ᶠ s in atTop, (∀ i, b i ∈ V s) ∧ (∀ i, Growth V (b.coord i) s) :=
  (eventually_all.mpr fun _ ↦ h.eventually_mem _).and
    (eventually_all.mpr fun _ ↦ h.growth _)

private lemma slope {a b : ℕ} (c : ℕ) (h : ∀ᶠ d in atTop, a * d ≤ b * d + c) :
    a ≤ b := by
  obtain ⟨d, hd, hc⟩ := (h.and (eventually_gt_atTop c)).exists
  by_contra! hba
  have := Nat.mul_le_mul_right d (show b + 1 ≤ a by omega)
  rw [Nat.succ_mul] at this
  omega

lemma DegreeFiltration.card_basis (h : DegreeFiltration V N g) [Fintype I] (b : Basis I k[X] A) :
    Fintype.card I = N := by
  let e := b.equivFun.restrictScalars k
  obtain ⟨s, hb, hc⟩ := (h.bounded b).exists
  have low (d) : block e d ≤ V (d + s) := by
    intro x hx
    rw [← b.sum_equivFun x]
    exact Submodule.sum_mem _ fun i _ ↦ h.of_smul ((mem_block e).mp hx i) (hb i)
  have high (d) : V d ≤ block e (d + s) := by
    intro x hx
    refine (mem_block e).mpr fun i ↦ ?_
    unfold e
    rw [LinearEquiv.restrictScalars_apply, Basis.equivFun_apply]
    exact hc i d x hx
  apply le_antisymm
  · apply slope (N * s + 1)
    filter_upwards [eventually_forall_ge_atTop.mpr h.hilbert] with d hd
    specialize hd (d + s) (Nat.le_add_right ..)
    have := h.finite (d + s)
    have hle := Submodule.finrank_mono (low d)
    rw [finrank_block, Nat.mul_succ] at hle
    rw [Nat.mul_add] at hd
    omega
  · apply slope (Fintype.card I * (s + 1) + g)
    filter_upwards [h.hilbert] with d hd
    have hle := Submodule.finrank_mono (high d)
    rw [finrank_block, Nat.add_assoc, Nat.mul_add] at hle
    omega

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
end
end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.AdaptedBasis
section

/-!
# A coefficient detects dual growth

For large `d`, take `L = 2d + 1` and consider linear forms whose
values on a fixed basis have degree at most `L`. Such a form has
growth at most `d` if its coefficient of degree `L` vanishes on
the degree-`d` part of the filtration.
-/

section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [IsScalarTower k k[X] A]

-- Shift up to the test coefficient.
private lemma improve (h : DegreeFiltration V N g) {d s : ℕ} {f : Dual k[X] A}
    (hz : ∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0)
    {x : A} (hx : x ∈ V s) (hx' : (f x).natDegree ≤ 2 * d + 1) :
    (f x).natDegree ≤ s + d := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hx'
  have hle : n + s ≤ d := by omega
  have H := hz _ (h.mono hle (h.of_smul (natDegree_X_pow_le n) hx))
  rw [map_smul, smul_eq_mul, hn, coeff_X_pow_mul] at H
  rw [leadingCoeff_eq_zero.mp H, natDegree_zero] at hlt
  omega

lemma DegreeFiltration.exists_block (h : DegreeFiltration V N g)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    ∀ᶠ d in atTop, ∃ F : Submodule k (Dual k[X] A),
      Module.Finite k F ∧
      finrank k F = N * (2 * d + 2) ∧
      ∀ f ∈ F, (∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0) → Growth V f d := by
  obtain ⟨s, hs, hb, hc⟩ := (h.growth_test.and (h.bounded b)).exists
  let e : Dual k[X] A ≃ₗ[k] (I → k[X]) := (b.constr k).symm
  filter_upwards [eventually_ge_atTop (3 * s)] with d hd
  refine ⟨block e (2 * d + 1), inferInstance, ?_, fun f hf hz ↦ ?_⟩
  · rw [finrank_block, h.card_basis b]
  -- Improve first on basis elements...
  have hfb (i) : (f (b i)).natDegree ≤ s + d :=
    improve h hz (hb i) ((mem_block e).mp hf i)
  -- ...then on the whole s-th step. Here the improved bound on basis
  -- elements implies degree ≤ (s + s) + (s + d) ≤ L.
  refine hs f d fun x hx ↦ improve h hz hx ?_
  rw [← b.sum_repr x, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact (natDegree_mul_le_of_le (hc i s x hx) (hfb i)).trans (by omega)

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
end
