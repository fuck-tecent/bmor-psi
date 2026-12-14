import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.RegularSequence

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Baker.AuxFunction -/
section
open Polynomial

namespace Matveev.Baker

abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ

structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ

variable {N : ℕ} (D : Data N)

namespace Data

def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r

def c (j : Idx N) : ℂ := j.2.2 * D.β₀

def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r

noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r

end Data

noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m

namespace Data

noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)

noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z

lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring

theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt

theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv

lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']

theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

end Data

end Matveev.Baker
end

/- Matveev.CohenMacaulay -/
section
open RingTheory.Sequence IsLocalRing
open scoped Pointwise

namespace Matveev.CohenMacaulay

universe u v

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

def HasDepth (M : Type v) [AddCommGroup M] [Module A M] (d : ℕ) : Prop :=
  ∃ rs : List A, rs.length = d ∧ (∀ r ∈ rs, r ∈ maximalIdeal A) ∧ IsWeaklyRegular M rs

variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

omit [IsLocalRing A] [Module.Finite A M] in
 
lemma isSMulRegular_iff_notMem {x : A} :
    IsSMulRegular M x ↔ ∀ p ∈ associatedPrimes A M, x ∉ p := by
  have h := biUnion_associatedPrimes_eq_compl_regular A M
  have h1 : x ∈ (⋃ p ∈ associatedPrimes A M, (p : Set A)) ↔ ¬ IsSMulRegular M x := by
    rw [h]; rfl
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at h1
  constructor
  · intro hx p hp hxp
    exact h1.mp ⟨p, hp, hxp⟩ hx
  · intro hx
    by_contra hcon
    obtain ⟨p, hp, hxp⟩ := h1.mpr hcon
    exact hx p hp hxp

omit [Module.Finite A M] in

lemma maximalIdeal_mem_exchange {x y : A} (hx : x ∈ maximalIdeal A)
    (hxM : IsSMulRegular M x) (hyM : IsSMulRegular M y)
    (h : maximalIdeal A ∈ associatedPrimes A (QuotSMulTop y M)) :
    ∀ z ∈ maximalIdeal A, ¬ IsSMulRegular (QuotSMulTop x M) z := by
  intro t ht htreg
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at h
  obtain ⟨-, zb, hz⟩ := h
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ zb
  have hann : ∀ a ∈ maximalIdeal A, a • z ∈ y • (⊤ : Submodule A M) := by
    intro a ha
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul] at ha
    exact (Submodule.Quotient.mk_eq_zero _).mp ha
  have hznot : z ∉ y • (⊤ : Submodule A M) := by
    intro hmem
    have h0 : (y • (⊤ : Submodule A M)).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have h1 : (1 : A) ∈ maximalIdeal A := by
      rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, h0, smul_zero]
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance) h1
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hann x hx)
  
  have hw1 : ∀ a ∈ maximalIdeal A, a • w ∈ x • (⊤ : Submodule A M) := by
    intro a ha
    obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hann a ha)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, trivial, ?_⟩
    refine hyM ?_
    show y • x • v = y • a • w
    rw [smul_comm y x v, hv, smul_comm y a w, hw, smul_comm]
  have hw2 : (x • (⊤ : Submodule A M)).mkQ w = 0 := by
    refine htreg ?_
    show t • (x • (⊤ : Submodule A M)).mkQ w = t • 0
    rw [smul_zero, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hw1 t ht)
  have hw3 : w ∈ x • (⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp hw2
  obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw3
  refine hznot ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, trivial, ?_⟩)
  refine hxM ?_
  show x • y • v = x • z
  rw [smul_comm x y v, hv, hw]

lemma exists_regular {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module A M₁] [Module.Finite A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂]
    [AddCommGroup M₃] [Module A M₃] [Module.Finite A M₃]
    (h₁ : maximalIdeal A ∉ associatedPrimes A M₁) (h₂ : maximalIdeal A ∉ associatedPrimes A M₂)
    (h₃ : maximalIdeal A ∉ associatedPrimes A M₃) :
    ∃ z ∈ maximalIdeal A, IsSMulRegular M₁ z ∧ IsSMulRegular M₂ z ∧ IsSMulRegular M₃ z := by
  set U : Set (Ideal A) := associatedPrimes A M₁ ∪ associatedPrimes A M₂ ∪ associatedPrimes A M₃ with hU
  have hfin : U.Finite :=
    ((associatedPrimes.finite A M₁).union (associatedPrimes.finite A M₂)).union
      (associatedPrimes.finite A M₃)
  have hprime : ∀ p ∈ U, p.IsPrime := by
    rintro p ((hp | hp) | hp) <;> exact IsAssociatedPrime.isPrime hp
  have hne : ∀ p ∈ U, ¬ maximalIdeal A ≤ p := by
    intro p hp hle
    have := hprime p hp
    have heq : p = maximalIdeal A := le_antisymm (le_maximalIdeal this.ne_top) hle
    rw [heq] at hp
    rcases hp with (hp | hp) | hp
    · exact h₁ hp
    · exact h₂ hp
    · exact h₃ hp
  have hav : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ p ∈ hfin.toFinset, ((id p : Ideal A) : Set A)) := by
    intro hsub
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun p hp _ _ ↦ hprime p (hfin.mem_toFinset.mp hp))).mp hsub
    exact hne p (hfin.mem_toFinset.mp hp) hle
  obtain ⟨z, hz, hzU⟩ := Set.not_subset.mp hav
  simp only [Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset, id] at hzU
  refine ⟨z, hz, ?_, ?_, ?_⟩ <;> rw [isSMulRegular_iff_notMem] <;> intro p hp hzp
  · exact hzU p (Or.inl (Or.inl hp)) hzp
  · exact hzU p (Or.inl (Or.inr hp)) hzp
  · exact hzU p (Or.inr hp) hzp

omit [IsNoetherianRing A] [Module.Finite A M] in
lemma notMem_associatedPrimes [IsNoetherianRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (h : IsSMulRegular M x) : maximalIdeal A ∉ associatedPrimes A M :=
  fun hm ↦ isSMulRegular_iff_notMem.mp h _ hm hx

theorem exchange (d : ℕ) : ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (y : A), HasDepth (A := A) M (d + 1) → y ∈ maximalIdeal A → IsSMulRegular M y →
    HasDepth (A := A) (QuotSMulTop y M) d := by
  induction d with
  | zero =>
    intro M _ _ _ y _ _ _
    exact ⟨[], rfl, by simp, IsWeaklyRegular.nil A _⟩
  | succ d ih =>
    intro M _ _ _ y ⟨rs, hlen, hmem, hreg⟩ hy hyM
    obtain ⟨x, rs₁, rfl⟩ : ∃ x rs₁, rs = x :: rs₁ := by
      cases rs with
      | nil => simp at hlen
      | cons x rs₁ => exact ⟨x, rs₁, rfl⟩
    obtain ⟨hxM, hreg₁⟩ := (isWeaklyRegular_cons_iff M x rs₁).mp hreg
    have hx : x ∈ maximalIdeal A := hmem x (by simp)
    have hlen₁ : rs₁.length = d + 1 := by simpa using hlen
    have hmem₁ : ∀ r ∈ rs₁, r ∈ maximalIdeal A := fun r hr ↦ hmem r (by simp [hr])
    obtain ⟨x₂, rs₂, rfl⟩ : ∃ x₂ rs₂, rs₁ = x₂ :: rs₂ := by
      cases rs₁ with
      | nil => simp at hlen₁
      | cons x₂ rs₂ => exact ⟨x₂, rs₂, rfl⟩
    have hx₂ : IsSMulRegular (QuotSMulTop x M) x₂ := ((isWeaklyRegular_cons_iff _ _ _).mp hreg₁).1
    have hx₂m : x₂ ∈ maximalIdeal A := hmem₁ x₂ (by simp)
    obtain ⟨z, hz, hzM, hzx, hzy⟩ := exists_regular (A := A) (M₁ := M) (M₂ := QuotSMulTop x M)
      (M₃ := QuotSMulTop y M) (notMem_associatedPrimes hx hxM) (notMem_associatedPrimes hx₂m hx₂)
      (fun h ↦ maximalIdeal_mem_exchange hx hxM hyM h x₂ hx₂m hx₂)
    
    obtain ⟨rs', hlen', hmem', hreg'⟩ := ih (QuotSMulTop x M) z ⟨x₂ :: rs₂, hlen₁, hmem₁, hreg₁⟩ hz hzx
    have hperm : IsWeaklyRegular M (z :: x :: rs') :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hxM (IsWeaklyRegular.cons hzx hreg')) (List.Perm.swap z x rs') (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · exact hx
          · exact hz
          · exact hmem' r hr)
    have hdepth : HasDepth (A := A) (QuotSMulTop z M) (d + 1) := by
      refine ⟨x :: rs', by simp [hlen'], ?_, ((isWeaklyRegular_cons_iff _ _ _).mp hperm).2⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hx
      · exact hmem' r hr
    
    have hyz : IsWeaklyRegular M [z, y] :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hyM (IsWeaklyRegular.cons hzy (IsWeaklyRegular.nil A _)))
        (List.Perm.swap z y []) (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hy
          · exact hz)
    have hyMz : IsSMulRegular (QuotSMulTop z M) y :=
      ((isWeaklyRegular_cons_iff _ _ _).mp ((isWeaklyRegular_cons_iff _ _ _).mp hyz).2).1
    obtain ⟨rs₃, hlen₃, hmem₃, hreg₃⟩ := ih (QuotSMulTop z M) y hdepth hy hyMz
    have hfin : IsWeaklyRegular M (y :: z :: rs₃) :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hzM (IsWeaklyRegular.cons hyMz hreg₃)) (List.Perm.swap y z rs₃) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · exact hz
          · exact hy
          · exact hmem₃ r hr)
    refine ⟨z :: rs₃, by simp [hlen₃], ?_, ((isWeaklyRegular_cons_iff _ _ _).mp hfin).2⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hz
    · exact hmem₃ r hr

lemma exists_associatedPrime_quot {x : A} (hx : x ∈ maximalIdeal A) (hxM : IsSMulRegular M x)
    {p : Ideal A} (hp : p ∈ associatedPrimes A M) :
    ∃ q ∈ associatedPrimes A (QuotSMulTop x M), p ≤ q ∧ x ∈ q := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
  obtain ⟨hpp, m, hm⟩ := hp
  
  set N : Submodule A M := Submodule.torsionBySet A M (p : Set A) with hN
  have hNmem : ∀ n : M, n ∈ N ↔ ∀ a ∈ p, a • n = 0 := fun n ↦ by
    rw [hN, Submodule.mem_torsionBySet_iff]
    exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h a ↦ h a a.2⟩
  have hmN : m ∈ N := (hNmem m).mpr fun a ha ↦ by
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
    exact ha
  have hm0 : m ≠ 0 := fun h0 ↦ by
    refine hpp.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot, h0, smul_zero]
  obtain ⟨n, hn, hnx⟩ : ∃ n ∈ N, n ∉ x • (⊤ : Submodule A M) := by
    by_contra! hcon
    have hle : N ≤ maximalIdeal A • N := by
      intro n hn
      obtain ⟨n', -, hn'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hcon n hn)
      have hn'N : n' ∈ N := (hNmem n').mpr fun a ha ↦ by
        refine hxM ?_
        show x • a • n' = x • 0
        rw [smul_zero, smul_comm, hn']
        exact (hNmem n).mp hn a ha
      rw [← hn']
      exact Submodule.smul_mem_smul hx hn'N
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) N
      (IsNoetherian.noetherian N) hle (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    rw [hbot, Submodule.mem_bot] at hmN
    exact hm0 hmN
  have hne : (x • (⊤ : Submodule A M)).mkQ n ≠ 0 := fun h0 ↦
    hnx ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hne
  refine ⟨q, hq, fun a ha ↦ hle ?_, hle ?_⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, (hNmem n).mp hn a ha, map_zero]
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul n x ⊤ trivial)

theorem le_ringKrullDim_of_mem_associatedPrimes (d : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M], HasDepth (A := A) M d →
      ∀ p ∈ associatedPrimes A M, (d : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
  induction d with
  | zero =>
    intro M _ _ _ _ p hp
    have := IsAssociatedPrime.isPrime hp
    exact ringKrullDim_nonneg_of_nontrivial
  | succ d ih =>
    intro M _ _ _ ⟨rs, hlen, hmem, hreg⟩ p hp
    obtain ⟨x, rs₁, rfl⟩ : ∃ x rs₁, rs = x :: rs₁ := by
      cases rs with
      | nil => simp at hlen
      | cons x rs₁ => exact ⟨x, rs₁, rfl⟩
    obtain ⟨hxM, hreg₁⟩ := (isWeaklyRegular_cons_iff M x rs₁).mp hreg
    have hx : x ∈ maximalIdeal A := hmem x (by simp)
    have hpp : p.IsPrime := IsAssociatedPrime.isPrime hp
    obtain ⟨q, hq, hpq, hxq⟩ := exists_associatedPrime_quot hx hxM hp
    have h1 := ih (QuotSMulTop x M) ⟨rs₁, by simpa using hlen, fun r hr ↦ hmem r (by simp [hr]), hreg₁⟩ q hq
    have hxp : Ideal.Quotient.mk p x ≠ 0 := fun h0 ↦
      isSMulRegular_iff_notMem.mp hxM p hp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have h2 : ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p) :=
      ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpq)
        (Ideal.Quotient.factor_surjective hpq) (r := Ideal.Quotient.mk p x)
        (mem_nonZeroDivisors_of_ne_zero hxp) (by
          rw [Ideal.Quotient.factor_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hxq)
    push_cast
    exact (add_le_add_left h1 1).trans h2

lemma ringKrullDim_le_card {p : Ideal A} (hp : p.IsPrime) (gs : List A)
    (hgs : ∀ g ∈ gs, g ∈ maximalIdeal A)
    (h : ∀ q : Ideal A, q.IsPrime → p ≤ q → (∀ g ∈ gs, g ∈ q) → q = maximalIdeal A) :
    ringKrullDim (A ⧸ p) ≤ gs.length := by
  classical
  set s : Finset (A ⧸ p) := (gs.map (Ideal.Quotient.mk p)).toFinset with hs
  have hcard : s.card ≤ gs.length := by
    refine (List.toFinset_card_le _).trans (by simp)
  have hloc : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  have hsub : (s : Set (A ⧸ p)) ⊆ Ring.jacobson (A ⧸ p) := by
    intro a ha
    simp only [hs, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have := (hgs g hg)
    obtain ⟨b, hb⟩ := hunit.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk p), Ideal.Quotient.eq] at hb
    have h1 : (1 : A) ∈ maximalIdeal A := by
      have h2 := le_maximalIdeal hp.ne_top hb
      have h3 := (maximalIdeal A).mul_mem_right b this
      have := (maximalIdeal A).sub_mem h3 h2
      simp at this
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance) h1
  have hdim : ringKrullDim ((A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p))) ≤ 0 := by
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
    refine Ring.krullDimLE_zero_iff.mpr fun I hI ↦ ?_
    
    set f : A →+* (A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p)) :=
      (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk p) with hf
    have hfs : Function.Surjective f :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hq : (I.comap f).IsPrime := Ideal.comap_isPrime f I
    have heq := h (I.comap f) hq (fun a ha ↦ by
        rw [Ideal.mem_comap, hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        exact I.zero_mem) (fun g hg ↦ by
        have : Ideal.Quotient.mk p g ∈ Ideal.span (s : Set (A ⧸ p)) :=
          Ideal.subset_span (by simp only [hs, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
                                exact ⟨g, hg, rfl⟩)
        rw [Ideal.mem_comap, hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr this]
        exact I.zero_mem)
    have hmax : (I.comap f).IsMaximal := by rw [heq]; infer_instance
    have hI2 : I = (I.comap f).map f := (Ideal.map_comap_of_surjective f hfs I).symm
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hfs hmax with htop | hm
    · exact absurd (hI2.trans htop) hI.ne_top
    · rw [hI2]; exact hm
  calc ringKrullDim (A ⧸ p) ≤ ringKrullDim ((A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p))) + s.card :=
        ringKrullDim_le_ringKrullDim_quotient_add_card s hsub
    _ ≤ 0 + s.card := by gcongr
    _ ≤ gs.length := by rw [zero_add]; exact_mod_cast hcard

theorem isWeaklyRegular_of_parameters (fs : List A) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasDepth (A := A) M fs.length → (∀ f ∈ fs, f ∈ maximalIdeal A) →
      (∀ q : Ideal A, q.IsPrime → Module.annihilator A M ≤ q → (∀ f ∈ fs, f ∈ q) →
        q = maximalIdeal A) → IsWeaklyRegular M fs := by
  induction fs with
  | nil => intro M _ _ _ _ _ _; exact IsWeaklyRegular.nil A M
  | cons f fs ih =>
    intro M _ _ _ hdepth hmem hmin
    have hf : f ∈ maximalIdeal A := hmem f (by simp)
    have hreg : IsSMulRegular M f := by
      rw [isSMulRegular_iff_notMem]
      intro p hp hfp
      have hpp : p.IsPrime := IsAssociatedPrime.isPrime hp
      have h1 := le_ringKrullDim_of_mem_associatedPrimes _ M hdepth p hp
      have h2 := ringKrullDim_le_card hpp fs (fun g hg ↦ hmem g (by simp [hg])) fun q hq hpq hgq ↦
        hmin q hq ((Submodule.annihilator_top.symm.le.trans (IsAssociatedPrime.annihilator_le hp)).trans hpq) (by
          intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hpq hfp
          · exact hgq g hg)
      have h3 : ((f :: fs).length : WithBot ℕ∞) ≤ (fs.length : ℕ) := h1.trans h2
      have h4 : (f :: fs).length ≤ fs.length := by exact_mod_cast h3
      simp at h4
    refine IsWeaklyRegular.cons hreg (ih (QuotSMulTop f M) ?_ (fun g hg ↦ hmem g (by simp [hg])) ?_)
    · exact exchange fs.length M f hdepth hf hreg
    · intro q hq hann hgq
      refine hmin q hq ?_ ?_
      · refine le_trans ?_ hann
        exact LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · refine hann (Module.mem_annihilator.mpr fun m ↦ ?_)
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
          rw [← map_smul]
          exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul m g ⊤ trivial)
        · exact hgq g hg

end Matveev.CohenMacaulay
end

/- Matveev.Cramer -/
section
open Finset

namespace Matveev

lemma abs_det_mul_prod_le {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m ℝ)
    (u v : m → ℝ) (hu : ∀ i, 0 ≤ u i) (h : ∀ i j, |N i j| * u i ≤ v j) :
    |N.det| * ∏ i, u i ≤ (Fintype.card m).factorial * ∏ j, v j := by
  have hσ : ∀ σ : Equiv.Perm m,
      |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i ≤ ∏ j, v j := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| = |∏ i, N (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, ← Equiv.prod_comp σ u, abs_prod, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ ↦ mul_nonneg (abs_nonneg _) (hu _)) fun i _ ↦ h (σ i) i
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i, N (σ i) i| * ∏ i, u i
      ≤ (∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)|) * ∏ i, u i :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (prod_nonneg fun i _ ↦ hu i)
    _ = ∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i := sum_mul ..
    _ ≤ ∑ _σ : Equiv.Perm m, ∏ j, v j := sum_le_sum fun σ _ ↦ hσ σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem cramer_reduction {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ℓ : ι → ℂ) (S : Finset ι) (hind : LinearIndependent ℤ (fun j : S ↦ ℓ j))
    (m : κ → ι → ℤ) (hm : LinearIndependent ℤ m) (hrel : ∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0)
    (hcard : Fintype.card κ = Fintype.card {j // j ∉ S})
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (X : κ → ℝ) (hX0 : ∀ i, 0 ≤ X i)
    (hX : ∀ i j, (|m i j| : ℝ) * A j ≤ X i)
    (b : ι → ℤ) (Xb : ℝ) (hXb : 0 ≤ Xb) (hb : ∀ j, (|b j| : ℝ) * A j ≤ Xb) :
    ∃ (Δ : ℤ) (b' : ι → ℤ), Δ ≠ 0 ∧ (∀ j, j ∉ S → b' j = 0) ∧
      (∑ j, (b' j : ℂ) * ℓ j = Δ * ∑ j, (b j : ℂ) * ℓ j) ∧
      (|Δ| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ i, X i ∧
      (∀ j, (|b' j| : ℝ) * A j * ∏ j ∈ Sᶜ, A j ≤
        (Fintype.card κ + 1).factorial * Xb * ∏ i, X i) ∧
      (∀ j, (∀ i, m i j = 0) → b' j = Δ * b j) := by
  classical
  let e : κ ≃ {j // j ∉ S} := Fintype.equivOfCardEq hcard
  let N : Matrix {j // j ∉ S} {j // j ∉ S} ℤ := fun j j' ↦ m (e.symm j') j
  let bc : {j // j ∉ S} → ℤ := fun j ↦ b j
  set Δ := N.det with hΔdef
  let z : {j // j ∉ S} → ℤ := N.cramer bc
  have hz : ∀ j : {j // j ∉ S}, ∑ j', m (e.symm j') j * z j' = Δ * b j := by
    intro j
    have := congrFun (Matrix.mulVec_cramer N bc) j
    simpa [Matrix.mulVec, dotProduct, N, bc] using this
  let b' : ι → ℤ := fun j ↦ Δ * b j - ∑ j', z j' * m (e.symm j') j
  
  have hprodc : ∀ f : ι → ℝ, ∏ j ∈ Sᶜ, f j = ∏ j : {j // j ∉ S}, f j := fun f ↦
    prod_subtype Sᶜ (fun x ↦ by simp) f
  have hcardc : Fintype.card {j // j ∉ S} = Fintype.card κ := hcard.symm
  have hXe : ∏ j' : {j // j ∉ S}, X (e.symm j') = ∏ i, X i := Equiv.prod_comp e.symm X
  have hΩc0 : 0 ≤ ∏ j ∈ Sᶜ, A j := prod_nonneg fun j _ ↦ (hA j).le
  
  have hdet : ∀ (M : Matrix {j // j ∉ S} {j // j ∉ S} ℤ) (v : {j // j ∉ S} → ℝ),
      (∀ j j', (|M j j'| : ℝ) * A j ≤ v j') →
      (|M.det| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ j', v j' := by
    intro M v hM
    have h1 := abs_det_mul_prod_le ((Int.castRingHom ℝ).mapMatrix M) (fun j ↦ A j) v
      (fun j ↦ (hA j).le) (fun j j' ↦ by simpa using hM j j')
    rw [← RingHom.map_det, hcardc] at h1
    rw [hprodc]
    simpa using h1
  have hΔ : (|Δ| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ i, X i := by
    rw [← hXe]
    exact hdet N (fun j' ↦ X (e.symm j')) fun j j' ↦ hX _ _
  
  have hzb : ∀ j', |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j ≤
      (Fintype.card κ).factorial * Xb * ∏ i, X i := by
    intro j'
    have h1 := hdet (N.updateCol j' bc) (Function.update (fun j'' ↦ X (e.symm j'')) j' Xb)
      (by
        intro j j''
        rw [Matrix.updateCol_apply]
        by_cases hj : j'' = j'
        · subst hj; simpa [bc] using hb j
        · simpa [hj, N] using hX (e.symm j'') j)
    rw [← Matrix.cramer_apply] at h1
    rw [prod_update_of_mem (mem_univ j'), sdiff_singleton_eq_erase] at h1
    have h2 : X (e.symm j') * ∏ j'' ∈ univ.erase j', X (e.symm j'') = ∏ i, X i := by
      rw [mul_prod_erase _ (fun j'' ↦ X (e.symm j'')) (mem_univ j'), hXe]
    have h3 := mul_le_mul_of_nonneg_left h1 (hX0 (e.symm j'))
    calc |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j
        = X (e.symm j') * ((|N.cramer bc j'| : ℝ) * ∏ j ∈ Sᶜ, A j) := by ring
      _ ≤ X (e.symm j') * ((Fintype.card κ).factorial *
            (Xb * ∏ j'' ∈ univ.erase j', X (e.symm j''))) := h3
      _ = (Fintype.card κ).factorial * Xb *
            (X (e.symm j') * ∏ j'' ∈ univ.erase j', X (e.symm j'')) := by ring
      _ = _ := by rw [h2]
  refine ⟨Δ, b', ?_, ?_, ?_, hΔ, ?_, ?_⟩
  · 
    intro hΔ0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hΔ0
    let v : ι → ℤ := fun j ↦ ∑ j', y j' * m (e.symm j') j
    have hvc : ∀ j, j ∉ S → v j = 0 := by
      intro j hj
      have := congrFun hy ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, N] at this
      simpa [v, mul_comm] using this
    have hvsum : ∑ j, (v j : ℂ) * ℓ j = 0 := by
      simp only [v, Int.cast_sum, Int.cast_mul, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j' _ ↦ ?_
      simp_rw [mul_assoc, ← mul_sum, hrel, mul_zero]
    have hvS : ∀ j, v j = 0 := by
      have hsum' : ∑ j : S, v j • ℓ j = 0 := by
        rw [sum_coe_sort S (fun j ↦ v j • ℓ j), ← hvsum]
        rw [← sum_subset (subset_univ S) (fun j _ hj ↦ by simp [hvc j hj])]
        simp [zsmul_eq_mul]
      have := Fintype.linearIndependent_iff.mp hind (fun j ↦ v j) hsum'
      intro j
      by_cases hj : j ∈ S
      · exact this ⟨j, hj⟩
      · exact hvc j hj
    apply hy0
    have hcomb : ∑ i, y (e i) • m i = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hvS j]
      exact Fintype.sum_equiv e _ _ fun i ↦ by simp
    have := Fintype.linearIndependent_iff.mp hm (fun i ↦ y (e i)) hcomb
    funext j'
    simpa using this (e.symm j')
  · intro j hj
    have := hz ⟨j, hj⟩
    simp only [b']
    rw [← this]
    simp [mul_comm]
  · have h2 : ∑ j, ((∑ j', z j' * m (e.symm j') j : ℤ) : ℂ) * ℓ j = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j' _ ↦ ?_
      simp_rw [mul_assoc, ← mul_sum, hrel, mul_zero]
    calc ∑ j, (b' j : ℂ) * ℓ j
        = ∑ j, ((Δ : ℂ) * ((b j : ℂ) * ℓ j) -
            ((∑ j', z j' * m (e.symm j') j : ℤ) : ℂ) * ℓ j) :=
          sum_congr rfl fun j _ ↦ by simp only [b']; push_cast; ring
      _ = _ := by rw [sum_sub_distrib, h2, sub_zero, mul_sum]
  · intro j
    have hj1 : |(b' j : ℝ)| * A j ≤ |(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j') := by
      have e1 : |(b' j : ℝ)| ≤ |(Δ : ℝ)| * |(b j : ℝ)| + ∑ j', |(z j' : ℝ)| * |(m (e.symm j') j : ℝ)| := by
        simp only [b']
        push_cast
        refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul]) ?_)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
      calc |(b' j : ℝ)| * A j
          ≤ (|(Δ : ℝ)| * |(b j : ℝ)| + ∑ j', |(z j' : ℝ)| * |(m (e.symm j') j : ℝ)|) * A j :=
            mul_le_mul_of_nonneg_right e1 (hA j).le
        _ = |(Δ : ℝ)| * (|(b j : ℝ)| * A j) + ∑ j', |(z j' : ℝ)| * (|(m (e.symm j') j : ℝ)| * A j) := by
            rw [add_mul, sum_mul]; congr 1 <;> [ring; exact sum_congr rfl fun _ _ ↦ by ring]
        _ ≤ |(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j') := by
            gcongr with j' _
            · exact hb j
            · exact hX _ _
    have hsum : (∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j ≤
        Fintype.card κ * ((Fintype.card κ).factorial * Xb * ∏ i, X i) := by
      rw [sum_mul]
      calc ∑ j', |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j
          ≤ ∑ _j' : {j // j ∉ S}, ((Fintype.card κ).factorial * Xb * ∏ i, X i) :=
            sum_le_sum fun j' _ ↦ hzb j'
        _ = _ := by rw [sum_const, card_univ, hcardc, nsmul_eq_mul]
    have hΔ' : |(Δ : ℝ)| * Xb * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * Xb * ∏ i, X i := by
      have := mul_le_mul_of_nonneg_right hΔ hXb
      linarith
    calc |(b' j : ℝ)| * A j * ∏ j ∈ Sᶜ, A j
        ≤ (|(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j :=
          mul_le_mul_of_nonneg_right hj1 hΩc0
      _ = |(Δ : ℝ)| * Xb * ∏ j ∈ Sᶜ, A j + (∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j := by
          ring
      _ ≤ (Fintype.card κ).factorial * Xb * ∏ i, X i +
            Fintype.card κ * ((Fintype.card κ).factorial * Xb * ∏ i, X i) := add_le_add hΔ' hsum
      _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  · intro j hj
    simp [b', hj]

end Matveev
end

/- Matveev.DiscHeight -/
section
open NumberField Module Matrix Finset

namespace Matveev.DiscHeight

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
 
lemma prod_le_card_pow (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ (Fintype.card κ : ℝ) ^ 2) :
    ∏ i, z i ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have h2 : (∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹) ≤ Fintype.card κ := by
    refine h1.trans ?_
    rw [div_le_iff₀ hn, ← sq]
    exact hs
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card κ :=
        (Real.rpow_inv_natCast_pow hP Fintype.card_ne_zero).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h2 _

open scoped ComplexOrder in
 
lemma norm_det_sq_le_one (B : Matrix κ κ ℂ) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖B.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  have hG := posSemidef_self_mul_conjTranspose B
  have hdet : (B * Bᴴ).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr : (B * Bᴴ).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h1 : ‖B.det‖ ^ 2 = ∏ i, hG.1.eigenvalues i := by
    have h := hG.1.det_eq_prod_eigenvalues
    rw [hdet] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  have h2 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, hG.1.eigenvalues i := by
    have h := hG.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  rw [h1]
  refine prod_le_card_pow _ hG.eigenvalues_nonneg ?_
  rw [← h2]
  calc ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ ∑ _i : κ, ∑ _j : κ, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        exact pow_le_one₀ (norm_nonneg _) (hB i j)
    _ = _ := by simp [sq]

lemma norm_det_sq_le (A : Matrix κ κ ℂ) (c : κ → ℝ) (hc : ∀ i, 0 < c i)
    (hA : ∀ i j, ‖A i j‖ ≤ c i) :
    ‖A.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ * (∏ i, c i) ^ 2 := by
  set B : Matrix κ κ ℂ := of fun i j ↦ ((c i)⁻¹ : ℂ) * A i j with hBdef
  have hAB : A = of fun i j ↦ (c i : ℂ) * B i j := by
    ext i j
    have : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
    simp [hBdef, this]
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := fun i j ↦ by
    rw [hBdef, of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hc i), inv_mul_le_iff₀ (hc i), mul_one]
    exact hA i j
  have hP : 0 ≤ ∏ i, c i := prod_nonneg fun i _ ↦ (hc i).le
  have hdet : ‖A.det‖ = (∏ i, c i) * ‖B.det‖ := by
    rw [hAB, det_mul_column, norm_mul, norm_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc i)]
  rw [hdet, mul_pow, mul_comm]
  gcongr
  exact norm_det_sq_le_one B hB

end Hadamard

section Monomials

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] (α : ι → K)

def mon (f : ι → ℕ) : K := ∏ j, α j ^ f j

def monSpan (e : ι → ℕ) : Submodule ℚ K := Submodule.span ℚ (mon α '' {f | f ≤ e})

omit [NumberField K] in
lemma mon_zero : mon α 0 = 1 := by simp [mon]

omit [NumberField K] in
lemma mon_add_single [DecidableEq ι] (f : ι → ℕ) (j : ι) :
    mon α (f + Pi.single j 1) = α j * mon α f := by
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

lemma one_mem_monSpan (e : ι → ℕ) : (1 : K) ∈ monSpan α e :=
  Submodule.subset_span ⟨0, fun _ ↦ Nat.zero_le _, mon_zero α⟩

omit [Fintype ι] in
 
lemma eq_top_of_stable (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) (W : Submodule ℚ K)
    (h1 : (1 : K) ∈ W) (hst : ∀ j, ∀ x ∈ W, α j * x ∈ W) : W = ⊤ := by
  have hadj : Algebra.adjoin ℚ (Set.range α) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, hK, IntermediateField.top_toSubalgebra]
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Algebra.adjoin ℚ (Set.range α) := by rw [hadj]; trivial
  have key : ∀ x ∈ W, y * x ∈ W := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hst j
    | algebraMap r =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem r hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact W.add_mem (hy trivial x hx) (hz trivial x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy trivial _ (hz trivial x hx)
  simpa using key 1 h1

lemma exists_monSpan_finrank (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) (k : ℕ)
    (hk : k + 1 ≤ finrank ℚ K) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ k ∧ k + 1 ≤ finrank ℚ (monSpan α e) := by
  classical
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have : monSpan α 0 ≠ ⊥ := fun h ↦ by
      have := one_mem_monSpan α 0
      rw [h, Submodule.mem_bot] at this
      exact one_ne_zero this
    have := Submodule.one_le_finrank_iff.mpr this
    omega
  | succ k ih =>
    obtain ⟨e, he, hfe⟩ := ih (by omega)
    by_cases hbig : k + 1 + 1 ≤ finrank ℚ (monSpan α e)
    · exact ⟨e, by omega, hbig⟩
    have hne : monSpan α e ≠ ⊤ := fun h ↦ by
      rw [h, finrank_top] at hbig
      omega
    obtain ⟨j, x, hx, hjx⟩ : ∃ j, ∃ x ∈ monSpan α e, α j * x ∉ monSpan α e := by
      by_contra! hcon
      exact hne (eq_top_of_stable α hK _ (one_mem_monSpan α e) hcon)
    obtain ⟨e', he'⟩ : ∃ e' : ι → ℕ, e' = e + Pi.single j 1 := ⟨_, rfl⟩
    have hsum : ∑ i, e' i = ∑ i, e i + 1 := by
      rw [he']
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    have hup : ∀ f : ι → ℕ, f ≤ e → f + Pi.single j 1 ≤ e' := fun f hf i ↦ by
      rw [he']
      exact Nat.add_le_add_right (hf i) _
    have hle : monSpan α e ≤ monSpan α e' := by
      refine Submodule.span_mono (Set.image_mono fun f hf i ↦ ?_)
      rw [he']
      exact (hf i).trans (Nat.le_add_right _ _)
    have hmul : monSpan α e ≤ (monSpan α e').comap (LinearMap.mulLeft ℚ (α j)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← mon_add_single]
      exact Submodule.subset_span ⟨_, hup f hf, rfl⟩
    have hlt : monSpan α e < monSpan α e' :=
      lt_of_le_of_ne hle fun h ↦ hjx (h ▸ hmul hx)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact ⟨e', by omega, by omega⟩

lemma exists_monomials (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ finrank ℚ K - 1 ∧
      ∃ f : (K →+* ℂ) → ι → ℕ, (∀ σ, f σ ≤ e) ∧ LinearIndependent ℚ fun σ ↦ mon α (f σ) := by
  have hD : 0 < finrank ℚ K := finrank_pos
  obtain ⟨e, he, hfe⟩ := exists_monSpan_finrank α hK (finrank ℚ K - 1) (by omega)
  refine ⟨e, he, ?_⟩
  have htop : monSpan α e = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℚ
    (fun f : {f : ι → ℕ // f ≤ e} ↦ mon α f.1)
  have hsp' : ⊤ ≤ Submodule.span ℚ (Set.range ((fun f : {f : ι → ℕ // f ≤ e} ↦ mon α f.1) ∘ a)) := by
    rw [hsp, ← htop, monSpan]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  let b := Basis.mk hli hsp'
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card (K →+* ℂ) = Fintype.card κ := by
    rw [Embeddings.card, finrank_eq_card_basis b]
  let ε : (K →+* ℂ) ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨fun σ ↦ (a (ε σ)).1, fun σ ↦ (a (ε σ)).2, ?_⟩
  exact hli.comp ε ε.injective

end Monomials

section Discr

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
 
noncomputable def emb (w : (K →+* ℂ) → K) : Matrix (K →+* ℂ) (K →+* ℂ) ℂ :=
  of fun σ τ ↦ σ (w τ)

lemma emb_sum (b : (K →+* ℂ) → K) (M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ) :
    emb (fun τ ↦ ∑ ρ, (M ρ τ : K) * b ρ) = emb b * M.map (fun z ↦ (z : ℂ)) := by
  ext σ τ
  simp [emb, Matrix.mul_apply, mul_comm]

open scoped Classical in

lemma discr_mul_absNorm_sq_le (I : Ideal (𝓞 K)) (w : (K →+* ℂ) → 𝓞 K) (hw : ∀ τ, w τ ∈ I)
    (hdet : (emb fun τ ↦ (w τ : K)).det ≠ 0) :
    |(discr K : ℝ)| * (Ideal.absNorm I : ℝ) ^ 2 ≤ ‖(emb fun τ ↦ (w τ : K)).det‖ ^ 2 := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    apply hdet
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    refine det_eq_zero_of_column_eq_zero τ fun σ ↦ ?_
    have : w τ = 0 := by simpa using hw τ
    simp [emb, this]
  let b : Basis (K →+* ℂ) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let bI : Basis (K →+* ℂ) ℤ I := Ideal.selfBasis b I hI
  let P : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := b.toMatrix ((↑) ∘ bI)
  let M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := bI.toMatrix fun τ ↦ ⟨w τ, hw τ⟩
  have h1 : (emb fun τ ↦ (w τ : K)) = emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) * M.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := bI.sum_repr ⟨w τ, hw τ⟩
    have h' := congrArg (fun x : I ↦ ((x : 𝓞 K) : K)) h
    simp only [Submodule.coe_sum, map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [M, Basis.toMatrix_apply]
  have h2 : emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) = emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) * P.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := b.sum_repr (bI τ : 𝓞 K)
    have h' := congrArg (fun x : 𝓞 K ↦ (x : K)) h
    simp only [map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [P, Basis.toMatrix_apply]
  have h3 : ‖(emb (fun ρ ↦ ((b ρ : 𝓞 K) : K))).det‖ ^ 2 = |(discr K : ℝ)| := by
    have h := discr_eq_basisMatrix_det_sq K
    have hB : emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) = (basisMatrix K)ᵀ := by
      ext σ τ
      simp [emb, b]
    rw [hB, det_transpose, ← norm_pow, ← h, Complex.norm_intCast]
  have hcast : ∀ Q : Matrix (K →+* ℂ) (K →+* ℂ) ℤ,
      (Q.map (fun z ↦ (z : ℂ))).det = ((Q.det : ℤ) : ℂ) := fun Q ↦
    (Int.cast_det (R := ℂ) Q).symm
  have hP : ‖((P.det : ℤ) : ℂ)‖ = Ideal.absNorm I := by
    have h := Ideal.natAbs_det_basis_change b I bI
    rw [← h, Complex.norm_intCast, Basis.det_apply, Nat.cast_natAbs, Int.cast_abs]
  rw [h1, h2, det_mul, det_mul, hcast, hcast] at hdet ⊢
  have hM0 : M.det ≠ 0 := fun h ↦ hdet (by simp [h])
  have hM : (1 : ℝ) ≤ ‖((M.det : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hM0
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h3, hP]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)

end Discr

section Main

variable {K : Type*} [Field K] [NumberField K]

lemma prod_infinitePlace_eq (x : K) :
    ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult = ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  classical
  rw [← prod_fiberwise univ InfinitePlace.mk (fun σ : K →+* ℂ ↦ max ‖σ x‖ 1)]
  refine prod_congr rfl fun v _ ↦ ?_
  have h : ∀ σ ∈ univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = v),
      max ‖σ x‖ 1 = max (v x) 1 := fun σ hσ ↦ by
    rw [← (mem_filter.mp hσ).2, InfinitePlace.apply]
  rw [prod_congr rfl h, prod_const, InfinitePlace.card_filter_mk_eq]

open Height in

lemma mulHeight₁_eq_mul (x : K) {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a)
    (hN : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (finrank ℚ K - 1)) :
    mulHeight₁ x = n * ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set t : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with ht
  have hx : x = (a : K) / n := by rw [← ha]; field_simp
  have eK : ![(a : K), (n : K)] = fun i ↦ (t i : K) := by
    funext i; fin_cases i <;> simp [t]
  have h0K : (fun i ↦ (t i : K)) ≠ 0 := fun h ↦ hnK (by simpa [t] using congrFun h 1)
  have hf := absNorm_mul_finprod_finitePlace_eq_one (x := t) (fun h ↦ h0K (by
    funext i; simp [h]))
  have hspan : Ideal.span (Set.range t) = Ideal.span {(n : 𝓞 K), a} := by
    rw [ht, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.pair_comm]
  rw [hspan, hN] at hf
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (t i : K) = ((n : ℝ) ^ (finrank ℚ K - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hf)
  have hinf : ∏ v : InfinitePlace K, (⨆ i, v (t i : K)) ^ v.mult =
      (n : ℝ) ^ finrank ℚ K * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq (K := K), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow]
    congr 1
    have hvn : v (n : K) = n := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hs : (⨆ i, v (t i : K)) = max (v (a : K)) (v (n : K)) := by
      rw [← Finset.sup'_univ_eq_ciSup]
      simp [t, Fin.univ_succ, Finset.sup'_insert]
    rw [hs, ← ha, map_mul, hvn, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_one]
  have hD : 0 < finrank ℚ K := finrank_pos
  rw [← prod_infinitePlace_eq]
  nth_rewrite 1 [hx]
  rw [mulHeight₁_div_eq_mulHeight, eK, NumberField.mulHeight_eq h0K, hfin, hinf]
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ K = d + 1 := ⟨finrank ℚ K - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel, pow_succ]
  field_simp

open scoped Classical in
 
lemma det_emb_ne_zero (w : (K →+* ℂ) → K) (hw : LinearIndependent ℚ w) : (emb w).det ≠ 0 := by
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let b := basisOfLinearIndependentOfCardEqFinrank hw hcard
  have hb : (b : (K →+* ℂ) → K) = w := coe_basisOfLinearIndependentOfCardEqFinrank hw hcard
  have h1 := Algebra.discr_not_zero_of_basis ℚ b
  have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ w
    (RingHom.equivRatAlgHom K ℂ)
  have h3 : Algebra.embeddingsMatrixReindex ℚ ℂ w (RingHom.equivRatAlgHom K ℂ) = (emb w)ᵀ := by
    ext σ τ
    simp [Algebra.embeddingsMatrixReindex, emb]
  rw [hb] at h1
  rw [h3, det_transpose] at h2
  intro h
  rw [h, zero_pow two_ne_zero] at h2
  exact h1 ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp h2)

variable {ι : Type*} [Fintype ι] (α : ι → K)

open Height in
 
theorem exists_discr_le (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ e : ι → ℕ, ∑ j, e j ≤ finrank ℚ K - 1 ∧
      |(discr K : ℝ)| ≤
        (finrank ℚ K : ℝ) ^ finrank ℚ K * (∏ j, mulHeight₁ (α j) ^ e j) ^ 2 := by
  classical
  obtain ⟨e, he, f, hf, hli⟩ := exists_monomials α hK
  refine ⟨e, he, ?_⟩
  choose n hn a ha hN using fun j ↦
    exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (α j)
  set D := finrank ℚ K with hDdef
  have hD : 0 < D := finrank_pos
  have hcard : Fintype.card (K →+* ℂ) = D := Embeddings.card K ℂ
  set N : ℕ := ∏ j, n j ^ e j with hNdef
  have hN0 : N ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hn j)
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  
  set I : Ideal (𝓞 K) := ∏ j, Ideal.span {(n j : 𝓞 K), a j} ^ e j with hI
  have hIN : I.absNorm = N ^ (D - 1) := by
    rw [hI, map_prod, hNdef, ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, hN, ← pow_mul, ← pow_mul, mul_comm]
  set w : (K →+* ℂ) → 𝓞 K := fun τ ↦ ∏ j, ((n j : 𝓞 K) ^ (e j - f τ j) * a j ^ f τ j) with hw
  have hwI : ∀ τ, w τ ∈ I := fun τ ↦ by
    refine Ideal.prod_mem_prod fun j _ ↦ ?_
    have h1 : (n j : 𝓞 K) ∈ Ideal.span {(n j : 𝓞 K), a j} := Ideal.subset_span (by simp)
    have h2 : a j ∈ Ideal.span {(n j : 𝓞 K), a j} := Ideal.subset_span (by simp)
    have h3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 (e j - f τ j))
      (Ideal.pow_mem_pow h2 (f τ j))
    rwa [← pow_add, Nat.sub_add_cancel (hf τ j)] at h3
  have hwK : ∀ τ, (w τ : K) = (N : K) * mon α (f τ) := fun τ ↦ by
    rw [hw, hNdef, mon]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    refine (congrArg (fun z : K ↦ (n j : K) ^ (e j - f τ j) * z ^ f τ j) (ha j).symm).trans ?_
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hf τ j)]
  have hEw : (emb fun τ ↦ (w τ : K)) = (N : ℂ) • emb fun τ ↦ mon α (f τ) := by
    ext σ τ
    simp [emb, hwK]
  have hdet0 : (emb fun τ ↦ mon α (f τ)).det ≠ 0 := det_emb_ne_zero _ hli
  have hdet : (emb fun τ ↦ (w τ : K)).det = (N : ℂ) ^ D * (emb fun τ ↦ mon α (f τ)).det := by
    rw [hEw, det_smul, hcard]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have h1 := discr_mul_absNorm_sq_le I w hwI (by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hNC) hdet0)
  rw [hdet, hIN, norm_mul, norm_pow, Complex.norm_natCast] at h1
  
  set c : (K →+* ℂ) → ℝ := fun σ ↦ ∏ j, max ‖σ (α j)‖ 1 ^ e j with hc
  have hc0 : ∀ σ, 0 < c σ := fun σ ↦ prod_pos fun j _ ↦ by positivity
  have h2 := norm_det_sq_le (emb fun τ ↦ mon α (f τ)) c hc0 (fun σ τ ↦ by
    simp only [emb, of_apply, mon, map_prod, map_pow, norm_prod, norm_pow, hc]
    gcongr with j _
    calc ‖σ (α j)‖ ^ f τ j ≤ max ‖σ (α j)‖ 1 ^ f τ j := by gcongr; exact le_max_left _ _
      _ ≤ max ‖σ (α j)‖ 1 ^ e j := pow_le_pow_right₀ (le_max_right _ _) (hf τ j))
  rw [hcard] at h2
  
  have h3 : |(discr K : ℝ)| ≤ (N : ℝ) ^ 2 * ‖(emb fun τ ↦ mon α (f τ)).det‖ ^ 2 := by
    have hpow : ((N : ℝ) ^ D) = (N : ℝ) ^ (D - 1) * N := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    push_cast at h1
    rw [hpow] at h1
    have hpos : (0 : ℝ) < ((N : ℝ) ^ (D - 1)) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (h1.trans_eq ?_) hpos
    ring
  have h4 : ∏ j, mulHeight₁ (α j) ^ e j = N * ∏ σ, c σ := by
    rw [hc, prod_comm, hNdef]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [mulHeight₁_eq_mul (α j) (hn j) (ha j) (hN j), mul_pow, prod_pow]
  rw [h4]
  calc |(discr K : ℝ)| ≤ (N : ℝ) ^ 2 * ‖(emb fun τ ↦ mon α (f τ)).det‖ ^ 2 := h3
    _ ≤ (N : ℝ) ^ 2 * ((D : ℝ) ^ D * (∏ σ, c σ) ^ 2) := by gcongr
    _ = _ := by ring

open Height in
 
theorem log_discr_le (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) {a : ℝ}
    (ha : ∀ j, logHeight₁ (α j) ≤ a) :
    Real.log |(discr K : ℝ)| ≤
      finrank ℚ K * Real.log (finrank ℚ K) + 2 * ((finrank ℚ K : ℝ) - 1) * a := by
  obtain ⟨e, he, hle⟩ := exists_discr_le α hK
  have hD : 0 < finrank ℚ K := finrank_pos
  have hD0 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hD
  have hH : ∀ j, 0 < mulHeight₁ (α j) := fun j ↦ mulHeight₁_pos (α j)
  have hP : 0 < ∏ j, mulHeight₁ (α j) ^ e j := prod_pos fun j _ ↦ pow_pos (hH j) _
  have hd0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h1 := Real.log_le_log hd0 hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod fun j _ ↦ (pow_pos (hH j) _).ne'] at h1
  have h2 : ∑ j, Real.log (mulHeight₁ (α j) ^ e j) ≤ (∑ j, (e j : ℝ)) * a := by
    rw [sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg _)
  have h3 : (∑ j, (e j : ℝ)) * a ≤ ((finrank ℚ K : ℝ) - 1) * a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨j⟩⟩
    · have hone : finrank ℚ K = 1 := by
        rw [Set.range_eq_empty, IntermediateField.adjoin_empty] at hK
        exact IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hK
      simp [hone]
    · have ha0 : 0 ≤ a := (zero_le_logHeight₁ (x := α j)).trans (ha j)
      refine mul_le_mul_of_nonneg_right ?_ ha0
      have h5 : ((∑ j, e j : ℕ) : ℝ) ≤ ((finrank ℚ K - 1 : ℕ) : ℝ) := by exact_mod_cast he
      rw [Nat.cast_sub hD] at h5
      push_cast at h5
      exact h5
  push_cast at h1
  linarith

end Main

end Matveev.DiscHeight
end
