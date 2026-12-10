import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part4FullSpaceL1 + Part5Char2PolyBridge) for the Goldbach proof bundle.

section Merged_Part4FullSpaceL1

open Polynomial Finset

namespace Char2Chowla.Part4

section HalfSpaceAndShear

theorem half_space_cauchy_schwarz_l1_bound {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (W : X → ℤ)
    (hsupp : ∀ x : X, x ∉ S → W x = 0)
    (hhalf : 2 * S.card ≤ Fintype.card X) :
    2 * (∑ x : X, |W x|) ^ 2 ≤ (Fintype.card X : ℤ) * ∑ x : X, (W x) ^ 2 := by
  have hsum_abs : (∑ x : X, |W x|) = ∑ x ∈ S, |W x| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x _ hxS
    rw [hsupp x hxS, abs_zero]
  have hsum_sq : (∑ x : X, (W x) ^ 2) = ∑ x ∈ S, (W x) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x _ hxS
    rw [hsupp x hxS, zero_pow (by decide : 2 ≠ 0)]
  rw [hsum_abs, hsum_sq]
  
  have hcs : (∑ x ∈ S, |W x|) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (W x) ^ 2 := by
    have hdiff_nonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (|W x| - |W y|) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexpand :
        (∑ x ∈ S, ∑ y ∈ S, (|W x| - |W y|) ^ 2) =
        2 * ((S.card : ℤ) * ∑ x ∈ S, (W x) ^ 2 - (∑ x ∈ S, |W x|) ^ 2) := by
      have h1 : ∀ x y : X, (|W x| - |W y|) ^ 2 = (W x) ^ 2 - 2 * (|W x| * |W y|) + (W y) ^ 2 := by
        intro x y
        have hax : |W x| ^ 2 = (W x) ^ 2 := sq_abs (W x)
        have hay : |W y| ^ 2 = (W y) ^ 2 := sq_abs (W y)
        nlinarith
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsum_sq_nonneg : 0 ≤ ∑ x ∈ S, (W x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hhalf_int : 2 * (S.card : ℤ) ≤ (Fintype.card X : ℤ) := by exact_mod_cast hhalf
  nlinarith

theorem half_space_parseval_normalized {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (W : X → ℤ) (q : ℤ)
    (hsupp : ∀ x : X, x ∉ S → W x = 0)
    (hhalf : 2 * S.card ≤ Fintype.card X)
    (hparseval : ∑ x : X, (W x) ^ 2 ≤ (Fintype.card X : ℤ) * q ^ 2) :
    2 * (∑ x : X, |W x|) ^ 2 ≤ (Fintype.card X : ℤ) ^ 2 * q ^ 2 := by
  have h1 := half_space_cauchy_schwarz_l1_bound S W hsupp hhalf
  have hcard_nonneg : (0 : ℤ) ≤ (Fintype.card X : ℤ) := by positivity
  nlinarith

theorem half_space_integrality_two_thirds_bound {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (g : X → ℤ)
    (hsupp : ∀ x : X, x ∉ S → g x = 0)
    (hhalf : 2 * S.card ≤ Fintype.card X) :
    3 * ∑ x : X, |g x| ≤ (∑ x : X, (g x) ^ 2) + (Fintype.card X : ℤ) := by
  have hsum_abs : (∑ x : X, |g x|) = ∑ x ∈ S, |g x| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x _ hxS
    rw [hsupp x hxS, abs_zero]
  have hsum_sq : (∑ x : X, (g x) ^ 2) = ∑ x ∈ S, (g x) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x _ hxS
    rw [hsupp x hxS, zero_pow (by decide : 2 ≠ 0)]
  rw [hsum_abs, hsum_sq]
  have hpt : ∀ n : ℤ, 3 * |n| ≤ n ^ 2 + 2 := by
    intro n
    have hsq : |n| ^ 2 = n ^ 2 := sq_abs n
    have hnn : 0 ≤ |n| := abs_nonneg n
    by_cases h0 : |n| = 0
    · nlinarith
    · by_cases h1 : |n| = 1
      · nlinarith
      · have h2 : 2 ≤ |n| := by omega
        nlinarith
  have hsum_le : ∑ x ∈ S, (3 * |g x|) ≤ ∑ x ∈ S, ((g x) ^ 2 + 2) :=
    Finset.sum_le_sum (fun x _ => hpt (g x))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hhalf_int : 2 * (S.card : ℤ) ≤ (Fintype.card X : ℤ) := by exact_mod_cast hhalf
  linarith

def signZ2 (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma signZ2_one : signZ2 1 = -1 := by decide

theorem translation_invariant_walsh_annihilation {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ℤ) (δ : A) (hinv : ∀ a : A, f (a + δ) = f a)
    (ℓ : A →+ ZMod 2) (hℓ : ℓ δ = 1) :
    ∑ a : A, f a * signZ2 (ℓ a) = 0 := by
  have hshift :
      (∑ a : A, f a * signZ2 (ℓ a)) = ∑ a : A, f (a + δ) * signZ2 (ℓ (a + δ)) :=
    (Fintype.sum_equiv (Equiv.addRight δ)
      (fun a => f (a + δ) * signZ2 (ℓ (a + δ)))
      (fun a => f a * signZ2 (ℓ a))
      (fun _ => rfl)).symm
  have hneg :
      (∑ a : A, f (a + δ) * signZ2 (ℓ (a + δ))) = -(∑ a : A, f a * signZ2 (ℓ a)) := by
    calc
      ∑ a : A, f (a + δ) * signZ2 (ℓ (a + δ))
          = ∑ a : A, (f a * signZ2 (ℓ a)) * (-1) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [hinv a, map_add, signZ2_add, hℓ, signZ2_one]
            ring
      _ = (∑ a : A, f a * signZ2 (ℓ a)) * (-1) := by rw [← Finset.sum_mul]
      _ = -(∑ a : A, f a * signZ2 (ℓ a)) := by ring
  linarith

theorem char2_general_shift_shear_cancel {E : Type*} [Field E] [CharP E 2]
    (x η y0 l : E) (hx : x ≠ 0) (hxη : x + η ≠ 0) :
    (y0 + l * x) ^ 3 / x + (y0 + l * (x + η)) ^ 3 / (x + η) =
      η * y0 ^ 3 / (x * (x + η)) + l ^ 2 * η * y0 + l ^ 3 * η ^ 2 := by
  have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  field_simp [hx, hxη]
  calc
    (y0 + l * x) ^ 3 * (x + η) + x * (y0 + l * (x + η)) ^ 3
        = η * (y0 * (y0 ^ 2 + l ^ 2 * x * (x + η)) + l ^ 3 * x * η * (x + η)) +
          2 * (y0 ^ 3 * x + 3 * l * y0 ^ 2 * x ^ 2 + 3 * l * y0 ^ 2 * x * η +
               3 * l ^ 2 * y0 * x ^ 3 + 4 * l ^ 2 * y0 * x ^ 2 * η + l ^ 2 * y0 * x * η ^ 2 +
               l ^ 3 * x ^ 4 + 2 * l ^ 3 * x ^ 3 * η + l ^ 3 * x ^ 2 * η ^ 2) := by ring
    _ = η * (y0 * (y0 ^ 2 + l ^ 2 * x * (x + η)) + l ^ 3 * x * η * (x + η)) := by
          rw [h2, zero_mul, add_zero]

end HalfSpaceAndShear

section SurjectiveFiberAverage

open scoped Classical

lemma card_fiber_eq_card_ker {U Q : Type*} [AddCommGroup U] [AddCommGroup Q]
    [Fintype U] [Fintype Q] (f : U →+ Q) (hf : Function.Surjective f) (q : Q) :
    (Finset.univ.filter (fun u : U => f u = q)).card =
      (Finset.univ.filter (fun u : U => f u = 0)).card := by
  rcases hf q with ⟨u₀, hu₀⟩
  refine Finset.card_bij (fun u _ => u - u₀) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, by rw [map_sub, hu.2, hu₀, sub_self]⟩
  · intro u₁ _ u₂ _ h
    exact sub_left_inj.mp h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨v + u₀, ?_, add_sub_cancel_right v u₀⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [map_add, hv.2, hu₀, zero_add]⟩

lemma card_domain_eq_card_codomain_mul_ker {U Q : Type*} [AddCommGroup U] [AddCommGroup Q]
    [Fintype U] [Fintype Q] (f : U →+ Q) (hf : Function.Surjective f) :
    Fintype.card U = Fintype.card Q * (Finset.univ.filter (fun u : U => f u = 0)).card := by
  have hpart : (∑ q : Q, (Finset.univ.filter (fun u : U => f u = q)).card) = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset U))
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    simpa using this.symm
  rw [← hpart]
  have hconst :
      (∑ q : Q, (Finset.univ.filter (fun u : U => f u = q)).card) =
      ∑ _q : Q, (Finset.univ.filter (fun u : U => f u = 0)).card :=
    Finset.sum_congr rfl (fun q _ => card_fiber_eq_card_ker f hf q)
  rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem surjective_addMonoidHom_fiber_average {U Q : Type*} [AddCommGroup U] [AddCommGroup Q]
    [Fintype U] [Fintype Q] (f : U →+ Q) (hf : Function.Surjective f) (φ : Q → ℤ) :
    (Fintype.card Q : ℤ) * (∑ u : U, φ (f u)) =
      (Fintype.card U : ℤ) * (∑ q : Q, φ q) := by
  have hfib :
      (∑ u : U, φ (f u)) =
      ∑ q : Q, ∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hinner : ∀ q : Q,
      (∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u)) =
      ((Finset.univ.filter (fun u : U => f u = 0)).card : ℤ) * φ q := by
    intro q
    have hcongr :
        (∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u)) =
        ∑ _u ∈ Finset.univ.filter (fun u : U => f u = q), φ q :=
      Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_eq_card_ker f hf q]
  rw [hfib]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hcard : (Fintype.card U : ℤ) =
      (Fintype.card Q : ℤ) * ((Finset.univ.filter (fun u : U => f u = 0)).card : ℤ) := by
    exact_mod_cast card_domain_eq_card_codomain_mul_ker f hf
  rw [hcard]
  ring

theorem surjective_crt_product_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Type*} [AddCommGroup U] [Fintype U]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
    (f : U →+ (∀ i : ι, Q i)) (hf : Function.Surjective f)
    (φ : ∀ i : ι, Q i → ℤ) :
    (∏ i : ι, (Fintype.card (Q i) : ℤ)) * (∑ u : U, ∏ i : ι, φ i (f u i)) =
      (Fintype.card U : ℤ) * ∏ i : ι, ∑ q : Q i, φ i q := by
  have havg := surjective_addMonoidHom_fiber_average f hf (fun x => ∏ i : ι, φ i (x i))
  have hcard_pi : (Fintype.card (∀ i : ι, Q i) : ℤ) = ∏ i : ι, (Fintype.card (Q i) : ℤ) := by
    rw [Fintype.card_pi]
    push_cast
    rfl
  rw [hcard_pi, ← Fintype.prod_sum] at havg
  exact havg

lemma surjective_addMonoidHom_fiber_average_rat {U Q : Type*} [AddCommGroup U] [AddCommGroup Q]
    [Fintype U] [Fintype Q] (f : U →+ Q) (hf : Function.Surjective f) (φ : Q → ℚ) :
    (Fintype.card Q : ℚ) * (∑ u : U, φ (f u)) =
      (Fintype.card U : ℚ) * (∑ q : Q, φ q) := by
  have hfib :
      (∑ u : U, φ (f u)) =
      ∑ q : Q, ∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hinner : ∀ q : Q,
      (∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u)) =
      ((Finset.univ.filter (fun u : U => f u = 0)).card : ℚ) * φ q := by
    intro q
    have hcongr :
        (∑ u ∈ Finset.univ.filter (fun u : U => f u = q), φ (f u)) =
        ∑ _u ∈ Finset.univ.filter (fun u : U => f u = q), φ q :=
      Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_eq_card_ker f hf q]
  rw [hfib]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hcard : (Fintype.card U : ℚ) =
      (Fintype.card Q : ℚ) * ((Finset.univ.filter (fun u : U => f u = 0)).card : ℚ) := by
    exact_mod_cast card_domain_eq_card_codomain_mul_ker f hf
  rw [hcard]
  ring

lemma surjective_crt_product_average_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Type*} [AddCommGroup U] [Fintype U]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
    (f : U →+ (∀ i : ι, Q i)) (hf : Function.Surjective f)
    (φ : ∀ i : ι, Q i → ℚ) :
    (∏ i : ι, (Fintype.card (Q i) : ℚ)) * (∑ u : U, ∏ i : ι, φ i (f u i)) =
      (Fintype.card U : ℚ) * ∏ i : ι, ∑ q : Q i, φ i q := by
  have havg := surjective_addMonoidHom_fiber_average_rat f hf (fun x => ∏ i : ι, φ i (x i))
  have hcard_pi : (Fintype.card (∀ i : ι, Q i) : ℚ) = ∏ i : ι, (Fintype.card (Q i) : ℚ) := by
    rw [Fintype.card_pi]
    push_cast
    rfl
  rw [hcard_pi, ← Fintype.prod_sum] at havg
  exact havg

end SurjectiveFiberAverage

section PlancherelAndBalancing

open scoped Classical

private lemma finset_prod_le_prod_rat {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℚ) (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    (∏ i ∈ s, a i) ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have hbx : a x ≤ b x := hab x (Finset.mem_insert_self x t)
    have hbx_nn : 0 ≤ b x := le_trans hax hbx
    have hat : 0 ≤ ∏ i ∈ t, a i :=
      Finset.prod_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hih : (∏ i ∈ t, a i) ≤ ∏ i ∈ t, b i :=
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
         (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hbx hih hat hbx_nn

theorem d1_d2_plancherel_l1_product_bound
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    {U : Type*} [AddCommGroup U] [Fintype U]
    {Q : ι₁ → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
    (f : U →+ (∀ i : ι₁, Q i)) (hf : Function.Surjective f)
    (g₁ : ∀ i : ι₁, Q i → ℚ) (g₂ : ι₂ → U → ℚ)
    (c B : ℚ) (_hc : 0 ≤ c) (hB : 0 ≤ B)
    (hg₁_nn : ∀ i q, 0 ≤ g₁ i q)
    (hg₂_nn : ∀ j u, 0 ≤ g₂ j u)
    (hg₂_le : ∀ j u, g₂ j u ≤ B)
    (hg₁_avg : ∀ i, ∑ q : Q i, g₁ i q ≤ c * (Fintype.card (Q i) : ℚ)) :
    (∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * (∏ j : ι₂, g₂ j u)) ≤
      (Fintype.card U : ℚ) * B ^ (Fintype.card ι₂) * c ^ (Fintype.card ι₁) := by
  
  have hstep1 :
      (∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * (∏ j : ι₂, g₂ j u)) ≤
      (∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * B ^ (Fintype.card ι₂)) := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    have hprod1_nn : 0 ≤ ∏ i : ι₁, g₁ i (f u i) :=
      Finset.prod_nonneg (fun i _ => hg₁_nn i (f u i))
    have hprod2_le : (∏ j : ι₂, g₂ j u) ≤ B ^ (Fintype.card ι₂) := by
      calc
        (∏ j : ι₂, g₂ j u) ≤ ∏ _j : ι₂, B :=
          finset_prod_le_prod_rat Finset.univ (fun j => g₂ j u) (fun _ => B)
            (fun j _ => hg₂_nn j u) (fun j _ => hg₂_le j u)
        _ = B ^ (Fintype.card ι₂) := by rw [Finset.prod_const, Finset.card_univ]
    exact mul_le_mul_of_nonneg_left hprod2_le hprod1_nn
  
  have hfib_Q :
      (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) * (∑ u : U, ∏ i : ι₁, g₁ i (f u i)) =
      (Fintype.card U : ℚ) * ∏ i : ι₁, ∑ q : Q i, g₁ i q :=
    surjective_crt_product_average_rat f hf g₁
  
  have hprod_le :
      (∏ i : ι₁, ∑ q : Q i, g₁ i q) ≤
      c ^ (Fintype.card ι₁) * (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) := by
    calc
      (∏ i : ι₁, ∑ q : Q i, g₁ i q)
          ≤ ∏ i : ι₁, (c * (Fintype.card (Q i) : ℚ)) :=
            finset_prod_le_prod_rat Finset.univ
              (fun i => ∑ q : Q i, g₁ i q)
              (fun i => c * (Fintype.card (Q i) : ℚ))
              (fun i _ => Finset.sum_nonneg (fun q _ => hg₁_nn i q))
              (fun i _ => hg₁_avg i)
      _ = (∏ _i : ι₁, c) * (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) := Finset.prod_mul_distrib
      _ = c ^ (Fintype.card ι₁) * (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) := by
            rw [Finset.prod_const, Finset.card_univ]
  have hQ_pos : 0 < ∏ i : ι₁, (Fintype.card (Q i) : ℚ) := by
    refine Finset.prod_pos (fun i _ => ?_)
    have : 0 < Fintype.card (Q i) := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hU_nn : (0 : ℚ) ≤ (Fintype.card U : ℚ) := by positivity
  have hBpow_nn : (0 : ℚ) ≤ B ^ (Fintype.card ι₂) := pow_nonneg hB _
  have hsum_D1_le :
      (∑ u : U, ∏ i : ι₁, g₁ i (f u i)) ≤ (Fintype.card U : ℚ) * c ^ (Fintype.card ι₁) := by
    have hmul :
        (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) * (∑ u : U, ∏ i : ι₁, g₁ i (f u i)) ≤
        (∏ i : ι₁, (Fintype.card (Q i) : ℚ)) * ((Fintype.card U : ℚ) * c ^ (Fintype.card ι₁)) := by
      rw [hfib_Q]
      have := mul_le_mul_of_nonneg_left hprod_le hU_nn
      linarith
    exact le_of_mul_le_mul_left hmul hQ_pos
  calc
    (∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * (∏ j : ι₂, g₂ j u))
        ≤ ∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * B ^ (Fintype.card ι₂) := hstep1
    _ = (∑ u : U, ∏ i : ι₁, g₁ i (f u i)) * B ^ (Fintype.card ι₂) := by rw [← Finset.sum_mul]
    _ ≤ ((Fintype.card U : ℚ) * c ^ (Fintype.card ι₁)) * B ^ (Fintype.card ι₂) :=
          mul_le_mul_of_nonneg_right hsum_D1_le hBpow_nn
    _ = (Fintype.card U : ℚ) * B ^ (Fintype.card ι₂) * c ^ (Fintype.card ι₁) := by ring

theorem affine_subbox_codimension_and_h_cancellation (m d k h mA mB : ℤ)
    (hm : mA + mB = m) (hd : d = m - k) :
    ((d - h) - (mA - h) = d - mA) ∧
    ((d - h) - (mB - h) = d - mB) ∧
    ((m - 2 * h) - 2 * (d - h) + (d - h) + ((d - mA) + (d - mB)) = d - h) ∧
    (2 * h + (d - h) = d + h) ∧
    (2 * (d + h + (d - h) - 2 * m) + h = h - 4 * k) := by
  refine ⟨by ring, by ring, by linarith, by ring, by linarith⟩

theorem exponent_balancing_core :
    ((1 - (2 : ℚ) / 3) / 2 = 1 / 6) ∧
    ((1 - (1 : ℚ) / 2) / 2 = 1 / 4) ∧
    (((71 : ℚ) / 100) ^ 2 > 1 / 2) ∧
    ((1 - (71 : ℚ) / 100) / 2 = 29 / 200) := by
  norm_num

theorem generating_function_euler_factor_identity (c t : ℚ) (ht : 1 - t ≠ 0) :
    (1 - (1 - c) * t) / (1 - t) = 1 + c * t / (1 - t) := by
  field_simp [ht]
  ring

end PlancherelAndBalancing

section OddDegreeM2mPlus1

theorem odd_degree_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (F₀ F₁ : R[X]) (m : ℕ) (hF₁_mon : F₁.Monic) (hF₁_deg : F₁.natDegree = m)
    (hF₀_deg : F₀.natDegree ≤ m) :
    (F₀ ^ 2 + X * F₁ ^ 2).Monic ∧ (F₀ ^ 2 + X * F₁ ^ 2).natDegree = 2 * m + 1 := by
  have hXF1_mon : (X * F₁ ^ 2).Monic := (monic_X).mul (hF₁_mon.pow 2)
  have hXF1_deg : (X * F₁ ^ 2).natDegree = 2 * m + 1 := by
    have h1 : (F₁ ^ 2).natDegree = 2 * m := by
      rw [hF₁_mon.natDegree_pow, hF₁_deg]
    have hne : F₁ ^ 2 ≠ 0 := (hF₁_mon.pow 2).ne_zero
    rw [natDegree_X_mul hne, h1]
  have hF0sq_lt : (F₀ ^ 2).natDegree < (X * F₁ ^ 2).natDegree := by
    have hle : (F₀ ^ 2).natDegree ≤ 2 * m :=
      (natDegree_pow_le (n := 2) (p := F₀)).trans (by omega)
    omega
  constructor
  · rw [add_comm]
    exact hXF1_mon.add_of_left (degree_lt_degree hF0sq_lt)
  · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hF0sq_lt, hXF1_deg]

theorem odd_degree_deriv_coeff_top {R : Type*} [CommRing R]
    (F : R[X]) (m : ℕ) (hmon : F.Monic) (hdeg : F.natDegree = 2 * m + 1) :
    F.derivative.coeff (2 * m) = ((2 * m + 1 : ℕ) : R) ∧
    ∀ j : ℕ, 2 * m < j → F.derivative.coeff j = 0 := by
  constructor
  · rw [coeff_derivative, ← hdeg, hmon.coeff_natDegree, one_mul]
    simp [hdeg]
  · intro j hj
    rw [coeff_derivative]
    have hgt : F.natDegree < j + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

theorem odd_degree_box_dimensions (m : ℕ) (hm : 2 ≤ m) :
    let mA := m / 2 + 1
    let mB := (m + 1) / 2
    mA + mB = m + 1 ∧ mA ≤ m ∧ mB ≤ m ∧ min (m - mA) (m - mB) = (m - 1) / 2 := by
  dsimp only
  omega

theorem char2_frobenius_split_squarefree_iff_isCoprime {K : Type*} [Field K] [CharP K 2]
    [PerfectField K] (F₀ F₁ : K[X]) :
    Squarefree (F₀ ^ 2 + X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ := by
  have h2 : (2 : K[X]) = 0 := by
    have : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, CharP.cast_eq_zero K 2, map_zero]
    simpa using this
  have hderiv_sq : ∀ p : K[X], (p ^ 2).derivative = 0 := fun p => by
    rw [sq, derivative_mul, mul_comm p.derivative p, ← two_mul, h2, zero_mul]
  have hF_deriv : (F₀ ^ 2 + X * F₁ ^ 2).derivative = F₁ ^ 2 := by
    rw [derivative_add, hderiv_sq, zero_add, derivative_mul, derivative_X, one_mul,
      hderiv_sq, mul_zero, add_zero]
  rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable, hF_deriv]
  constructor
  · intro hcop
    have h1 : IsCoprime (F₀ ^ 2) (F₁ ^ 2) := by
      rcases hcop with ⟨a, b, hab⟩
      refine ⟨a, a * X + b, ?_⟩
      calc a * F₀ ^ 2 + (a * X + b) * F₁ ^ 2 = a * (F₀ ^ 2 + X * F₁ ^ 2) + b * F₁ ^ 2 := by ring
        _ = 1 := hab
    exact (IsCoprime.pow_iff (m := 2) (n := 2) (by decide) (by decide)).mp h1
  · intro hcop
    have h1 : IsCoprime (F₀ ^ 2) (F₁ ^ 2) :=
      (IsCoprime.pow_iff (m := 2) (n := 2) (by decide) (by decide)).mpr hcop
    rcases h1 with ⟨a, b, hab⟩
    refine ⟨a, b - a * X, ?_⟩
    calc a * (F₀ ^ 2 + X * F₁ ^ 2) + (b - a * X) * F₁ ^ 2 = a * F₀ ^ 2 + b * F₁ ^ 2 := by ring
      _ = 1 := hab

end OddDegreeM2mPlus1

end Char2Chowla.Part4

end Merged_Part4FullSpaceL1

section Merged_Part5Char2PolyBridge

open Polynomial Finset

namespace Char2Chowla.Part5

noncomputable abbrev muZMod2 : (ZMod 2)[X] → ℤ :=
  @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _

theorem mu_eq_pow_factors (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = (-1) ^ (UniqueFactorizationMonoid.factors F).card := by
  unfold muZMod2
  exact hF.moebius_eq

theorem mu_of_not_squarefree (F : (ZMod 2)[X]) (hF : ¬ Squarefree F) :
    muZMod2 F = 0 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_of_not_squarefree hF

theorem mu_irreducible (F : (ZMod 2)[X]) (hF : Irreducible F) :
    muZMod2 F = -1 := by
  unfold muZMod2
  exact hF.moebius_eq

theorem mu_mul_coprime (F G : (ZMod 2)[X]) (h : IsRelPrime F G) :
    muZMod2 (F * G) = muZMod2 F * muZMod2 G := by
  unfold muZMod2
  exact h.moebius_mul

theorem mu_one : muZMod2 1 = 1 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_one

noncomputable instance instFintypeDegreeLT (n : ℕ) :
    Fintype (Polynomial.degreeLT (ZMod 2) n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm

noncomputable abbrev monicEquiv (n : ℕ) :
    {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} ≃ Polynomial.degreeLT (ZMod 2) n :=
  @Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n

noncomputable instance instFintypeMonicDeg (n : ℕ) :
    Fintype {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} :=
  Fintype.ofEquiv (Polynomial.degreeLT (ZMod 2) n) (monicEquiv n).symm

theorem card_monic_deg_zmod2 (n : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = 2 ^ n := by
  rw [Fintype.card_congr (monicEquiv n),
      Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem card_even_split_box (m : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = m} *
    Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ (2 * m) := by
  have hdeg : Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ m := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) m).toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [card_monic_deg_zmod2, hdeg, ← pow_add, two_mul]

noncomputable def split0 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))

noncomputable def split1 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))

theorem zmod2_sq : ∀ c : ZMod 2, c ^ 2 = c := by decide

theorem expand_two_injective : Function.Injective (Polynomial.expand (ZMod 2) 2) :=
  Polynomial.expand_injective (by decide)

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : ((2 : ℕ) : (ZMod 2)[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h

private lemma char2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  calc
    (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma sq_eq_expand_two (g : (ZMod 2)[X]) :
    g ^ 2 = Polynomial.expand (ZMod 2) 2 g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq_poly, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.expand_monomial]
    have hm : (monomial n a : (ZMod 2)[X]) ^ 2 = monomial (2 * n) (a ^ 2) := by
      have h1 : (monomial n a : (ZMod 2)[X]) = C a * X ^ n := (C_mul_X_pow_eq_monomial).symm
      have h2 : (monomial (2 * n) (a ^ 2) : (ZMod 2)[X]) = C (a ^ 2) * X ^ (2 * n) :=
        (C_mul_X_pow_eq_monomial).symm
      rw [h1, h2, mul_pow, ← C_pow, ← pow_mul, mul_comm n 2]
    rw [hm, zmod2_sq, mul_comm]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  let φ : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := fun p q => by simp }
  exact map_sum φ f s

private lemma coeff_split0 (F : (ZMod 2)[X]) (j : ℕ) :
    (split0 F).coeff j = F.coeff (2 * j) := by
  unfold split0
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

private lemma coeff_split1 (F : (ZMod 2)[X]) (j : ℕ) :
    (split1 F).coeff j = F.coeff (2 * j + 1) := by
  unfold split1
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

theorem frobenius_split_exists (F : (ZMod 2)[X]) :
    F = (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 := by
  ext n
  rw [coeff_add, sq_eq_expand_two (split0 F), sq_eq_expand_two (split1 F)]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hn : j + j = 2 * j := by ring
    rw [hn, coeff_expand_mul' (by decide : 0 < 2), coeff_split0]
    cases j with
    | zero => simp
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, coeff_expand (by decide : 0 < 2)]
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd, add_zero]
  · rw [coeff_expand (by decide : 0 < 2)]
    have hodd : ¬ (2 ∣ 2 * j + 1) := by rintro ⟨t, ht⟩; omega
    rw [ite_eq_right hodd, zero_add, coeff_X_mul, coeff_expand_mul' (by decide : 0 < 2),
      coeff_split1]

private lemma zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [zmod2_add_self y]
    _ = (x + y) + y := by rw [add_assoc]
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

private lemma poly_eq_of_add_eq_zero {p q : (ZMod 2)[X]} (h : p + q = 0) : p = q := by
  ext n
  have hn : p.coeff n + q.coeff n = 0 := by
    have := congrArg (fun t : (ZMod 2)[X] => t.coeff n) h
    simpa [coeff_add] using this
  exact zmod2_eq_of_add_eq_zero hn

theorem frobenius_split_unique {F A B A' B' : (ZMod 2)[X]}
    (h : A ^ 2 + Polynomial.X * B ^ 2 = A' ^ 2 + Polynomial.X * B' ^ 2) :
    A = A' ∧ B = B' := by
  have hz : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  have hsum : (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) = 0 := by
    calc
      (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2)
          = (A ^ 2 + X * B ^ 2) + (A' ^ 2 + X * B' ^ 2) := by ring
      _ = (A' ^ 2 + X * B' ^ 2) + (A' ^ 2 + X * B' ^ 2) := by rw [h]
      _ = 2 * (A' ^ 2 + X * B' ^ 2) := by ring
      _ = 0 := by rw [hz, zero_mul]
  have hsq : (A + A') ^ 2 = X * (B + B') ^ 2 := by
    rw [char2_add_sq_poly, char2_add_sq_poly]
    calc
      A ^ 2 + A' ^ 2
          = (A ^ 2 + A' ^ 2) + 2 * (X * (B ^ 2 + B' ^ 2)) := by rw [hz, zero_mul, add_zero]
      _ = (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) + X * (B ^ 2 + B' ^ 2) := by ring
      _ = 0 + X * (B ^ 2 + B' ^ 2) := by rw [hsum, zero_add]
      _ = X * (B ^ 2 + B' ^ 2) := zero_add _
  have hA : A + A' = 0 := by
    ext j
    have hkey : ((A + A') ^ 2).coeff (2 * j) = (X * (B + B') ^ 2).coeff (2 * j) := by
      rw [hsq]
    rw [sq_eq_expand_two, coeff_expand_mul' (by decide : 0 < 2)] at hkey
    rw [coeff_zero]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero] at hkey
      exact hkey
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, sq_eq_expand_two, coeff_expand (by decide : 0 < 2)] at hkey
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd] at hkey
      exact hkey
  have hB : B + B' = 0 := by
    have h0 : (A + A') ^ 2 = 0 := by rw [hA, zero_pow (by decide)]
    have hX0 : X * (B + B') ^ 2 = 0 := by rw [← hsq, h0]
    have hsq0 : (B + B') ^ 2 = 0 := by
      ext n
      rw [coeff_zero]
      have hn := congrArg (fun t : (ZMod 2)[X] => t.coeff (n + 1)) hX0
      rw [coeff_zero, coeff_X_mul] at hn
      exact hn
    have hexp : Polynomial.expand (ZMod 2) 2 (B + B') = Polynomial.expand (ZMod 2) 2 0 := by
      rw [map_zero, ← sq_eq_expand_two, hsq0]
    exact expand_two_injective hexp
  exact ⟨poly_eq_of_add_eq_zero hA, poly_eq_of_add_eq_zero hB⟩

theorem frobenius_split_exists_unique (F : (ZMod 2)[X]) :
    ∃! p : (ZMod 2)[X] × (ZMod 2)[X], F = (p.1) ^ 2 + Polynomial.X * (p.2) ^ 2 := by
  refine ⟨(split0 F, split1 F), frobenius_split_exists F, ?_⟩
  rintro ⟨A, B⟩ hAB
  have hAB' : (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 = A ^ 2 + Polynomial.X * B ^ 2 :=
    (frobenius_split_exists F).symm.trans hAB
  have huniq := frobenius_split_unique (F := F) hAB'
  exact Prod.ext huniq.1.symm huniq.2.symm

theorem char2_derivative_coeff_eq_zero_of_odd (G : (ZMod 2)[X]) (n : ℕ) (hn : Odd n) :
    (Polynomial.derivative G).coeff n = 0 := by
  rw [coeff_derivative]
  have h1 : (↑n + 1 : ZMod 2) = 0 := by
    rcases hn with ⟨k, hk⟩
    have hk2 : n + 1 = 2 * (k + 1) := by omega
    have hcast : (↑n + 1 : ZMod 2) = ((n + 1 : ℕ) : ZMod 2) := by push_cast; rfl
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hcast, hk2, Nat.cast_mul, h2, zero_mul]
  rw [h1, mul_zero]

theorem char2_derivative_natDegree_le_2s_sub_2 (G : (ZMod 2)[X]) (s : ℕ) (hs : 1 ≤ s)
    (hG : G.natDegree ≤ 2 * s) :
    (Polynomial.derivative G).natDegree ≤ 2 * s - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [coeff_derivative]
    have hgt : G.natDegree < n + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · exact char2_derivative_coeff_eq_zero_of_odd G n ⟨k, hk⟩

theorem char2_pf_cleared_natDegree_le_2s_sub_2 (s : ℕ) (hs : 1 ≤ s)
    (h : Fin (2 * s) → (ZMod 2)[X]) (hh : ∀ j, (h j).natDegree ≤ 1) :
    (Polynomial.derivative (∏ j : Fin (2 * s), (Polynomial.X + h j))).natDegree ≤ 2 * s - 2 := by
  apply char2_derivative_natDegree_le_2s_sub_2 _ s hs
  calc
    (∏ j : Fin (2 * s), (X + h j)).natDegree
        ≤ ∑ j : Fin (2 * s), (X + h j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j : Fin (2 * s), 1 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        calc
          (X + h j).natDegree ≤ max X.natDegree (h j).natDegree := natDegree_add_le _ _
          _ = max 1 (h j).natDegree := by rw [natDegree_X]
          _ ≤ 1 := max_le le_rfl (hh j)
    _ = 2 * s := by simp

theorem char2_pf_numerator_eq_derivative (s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (hh : ∀ j, Polynomial.derivative (h j) = 0) :
    Polynomial.derivative (∏ j : Fin (2 * s), (Polynomial.X + h j)) =
      ∑ j : Fin (2 * s), ∏ i ∈ Finset.univ.erase j, (Polynomial.X + h i) := by
  rw [Polynomial.derivative_prod_finset]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [derivative_add, derivative_X, hh j, add_zero, mul_one]

theorem witt_inf_phase_signed_eq_one (m : ℕ) :
    (-1 : ZMod 4) ^ m * (1 + 2 * (m : ZMod 4)) = 1 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm : k + k = 2 * k := by ring
    rw [hm, pow_mul]
    have h1 : (-1 : ZMod 4) ^ 2 = 1 := by decide
    rw [h1, one_pow, one_mul]
    push_cast
    have hkey : (1 + 2 * (2 * (k : ZMod 4)) : ZMod 4) - 1 = (4 : ZMod 4) * (k : ZMod 4) := by
      ring
    rw [h4, zero_mul] at hkey
    exact sub_eq_zero.mp hkey
  · rw [pow_add, pow_mul, pow_one]
    have h1 : (-1 : ZMod 4) ^ 2 = 1 := by decide
    rw [h1, one_pow, one_mul]
    push_cast
    have hkey : (-1 : ZMod 4) * (1 + 2 * (2 * (k : ZMod 4) + 1)) - 1 =
        -(4 : ZMod 4) * (1 + (k : ZMod 4)) := by ring
    rw [h4, neg_zero, zero_mul] at hkey
    exact sub_eq_zero.mp hkey

theorem witt_inf_phase_unsigned_ne_one_of_odd (m : ℕ) (hm : Odd m) :
    (1 + 2 * (m : ZMod 4)) ≠ 1 := by
  rcases hm with ⟨k, rfl⟩
  intro h
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast at h
  have hkey : (1 + 2 * (2 * (k : ZMod 4) + 1) : ZMod 4) - 1 =
      2 + (4 : ZMod 4) * (k : ZMod 4) := by ring
  rw [h4, zero_mul, add_zero] at hkey
  have h2 : (2 : ZMod 4) = 0 := by
    calc
      (2 : ZMod 4) = (1 + 2 * (2 * (k : ZMod 4) + 1) : ZMod 4) - 1 := by
        rw [hkey]
      _ = 0 := by rw [h]; ring
  exact absurd h2 (by decide)

theorem c1_exponent_comparison (m K : ℕ) (hK : 3 * K ≤ m) : 2 * K ≤ m - K := by
  omega

theorem c1_two_term_exponent_domination (q m K : ℕ) (hq : 2 ≤ q) (hK : 3 * K ≤ m) :
    q ^ (2 * K) ≤ q ^ (m - K) :=
  pow_le_pow_right' (by omega : 1 ≤ q) (c1_exponent_comparison m K hK)

theorem even_degree_split_monic (m : ℕ) (F0 F1 : (ZMod 2)[X])
    (hF0 : F0.Monic) (hF0deg : F0.natDegree = m) (hF1 : F1.natDegree < m) :
    (F0 ^ 2 + Polynomial.X * F1 ^ 2).Monic ∧
      (F0 ^ 2 + Polynomial.X * F1 ^ 2).natDegree = 2 * m := by
  have hsq_monic : (F0 ^ 2).Monic := hF0.pow 2
  have hsq_deg : (F0 ^ 2).natDegree = 2 * m := by
    rw [natDegree_pow, hF0deg]
  have hF1sq_deg : (F1 ^ 2).natDegree = 2 * F1.natDegree := natDegree_pow F1 2
  have hX_deg : (X * F1 ^ 2).natDegree < (F0 ^ 2).natDegree := by
    calc
      (X * F1 ^ 2).natDegree ≤ X.natDegree + (F1 ^ 2).natDegree := natDegree_mul_le
      _ = 1 + 2 * F1.natDegree := by rw [natDegree_X, hF1sq_deg]
      _ < 2 * m := by omega
      _ = (F0 ^ 2).natDegree := hsq_deg.symm
  refine ⟨?_, ?_⟩
  · exact Monic.add_of_left hsq_monic (degree_lt_degree hX_deg)
  · rw [natDegree_add_eq_left_of_natDegree_lt hX_deg, hsq_deg]

theorem odd_degree_split_monic (m : ℕ) (F0 F1 : (ZMod 2)[X])
    (hF1 : F1.Monic) (hF1deg : F1.natDegree = m) (hF0 : F0.natDegree ≤ m) :
    (F0 ^ 2 + Polynomial.X * F1 ^ 2).natDegree = 2 * m + 1 := by
  have hXmonic : (X * F1 ^ 2).Monic := monic_X.mul (hF1.pow 2)
  have hXdeg : (X * F1 ^ 2).natDegree = 1 + 2 * m := by
    rw [Monic.natDegree_mul monic_X (hF1.pow 2), natDegree_X, natDegree_pow, hF1deg]
  have hF0sq : (F0 ^ 2).natDegree < (X * F1 ^ 2).natDegree := by
    rw [natDegree_pow, hXdeg]
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt hF0sq, hXdeg]
  ring

theorem c2_even_branch_window (m d k hdeg : ℕ) (hd : d = m - k)
    (hk1 : 1 ≤ k) (hk2 : k ≤ d - hdeg) :
    1 ≤ k ∧ k ≤ d - hdeg ∧ d < m ∧ hdeg ≤ d - 1 := by
  omega

end Char2Chowla.Part5

end Merged_Part5Char2PolyBridge
