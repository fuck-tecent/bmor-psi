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

/-
来源：https://github.com/CappuChira/fq-char2-full-chowla-collapse
作者：HY Wang / CappuChira。复用步骤：迁移命名空间、拆分模块、调整合法语法并编译核对。
上游部分文件另有原始声明：Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
上游根目录许可如下：
MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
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
