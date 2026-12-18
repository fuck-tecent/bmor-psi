import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Positivity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Dist
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PeriodicResidueSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem periodic_residue_sum_le (q W : ℕ) [NeZero q]
    (F : ZMod q → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Finset.Ioc 0 W, F (n : ZMod q)) ≤
      ((W : ℝ) / q + 1) * ∑ x : ZMod q, F x := by
  classical
  have hmaps (n : ℕ) (_ : n ∈ Finset.Ioc 0 W) :
      (n : ZMod q) ∈ (Finset.univ : Finset (ZMod q)) := Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have heq : ((Finset.Ioc 0 W).filter (fun n : ℕ => (n : ZMod q) = x)) =
      (Finset.Ioc 0 W).filter (fun n => Nat.ModEq q n x.val) := by
    ext n
    have hc : (n : ZMod q) = x ↔ Nat.ModEq q n x.val := by
      calc
        _ ↔ (n : ZMod q) = (x.val : ZMod q) := by rw [ZMod.natCast_zmod_val]
        _ ↔ _ := ZMod.natCast_eq_natCast_iff n x.val q
    simp only [Finset.mem_filter, hc]
  have hb := integer_interval_residue_error 0 W q x.val (Nat.zero_le _)
    (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcard : (((Finset.Ioc 0 W).filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ) ≤
      (W : ℝ) / q + 1 := by
    rw [heq]
    have hh := (abs_le.mp hb).2
    simp only [Nat.cast_zero, sub_zero] at hh
    linarith
  calc
    _ = (((Finset.Ioc 0 W).filter (fun n : ℕ => (n : ZMod q) = x)).card : ℝ) * F x := by
      calc
        _ = ∑ _n ∈ (Finset.Ioc 0 W).filter (fun n : ℕ => (n : ZMod q) = x), F x := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [(Finset.mem_filter.mp hn).2]
        _ = _ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hF x)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WeightedPolynomialRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem weighted_univariate_roots_le {A : Type*} [Fintype A]
    (value : A → ℚ) (hinj : Function.Injective value) (P : Polynomial ℚ) (hP : P ≠ 0)
    (μ : A → ℝ) (α : ℝ) (hα : 0 ≤ α) (hμ : ∀ a, μ a ≤ α) :
    (∑ a : A, if P.eval (value a) = 0 then μ a else 0) ≤ (P.natDegree : ℝ) * α := by
  classical
  let S := Finset.univ.filter fun a => P.eval (value a) = 0
  have hc : S.card ≤ P.natDegree := by
    apply (Finset.card_le_card_of_injOn value (t := P.roots.toFinset) ?_ hinj.injOn).trans
      (P.roots.toFinset_card_le.trans P.card_roots')
    intro a ha
    change value a ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ a ∈ S, μ a := (Finset.sum_filter _ _).symm
    _ ≤ ∑ _a ∈ S, α := Finset.sum_le_sum fun a _ => hμ a
    _ = (S.card : ℝ) * α := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hα

theorem weighted_polynomial_roots_le {A : Type*} [Fintype A]
    (value : A → ℚ) (hinj : Function.Injective value) (α : ℝ) (hα : 0 ≤ α) :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℚ), P ≠ 0 →
      ∀ μ : Fin n → A → ℝ,
      (∀ i a, 0 ≤ μ i a) → (∀ i, ∑ a, μ i a = 1) → (∀ i a, μ i a ≤ α) →
      (∑ x : Fin n → A, productPrior μ x *
        (if MvPolynomial.eval (fun i => value (x i)) P = 0 then 1 else 0)) ≤
          (P.totalDegree : ℝ) * α := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hP μ _ _ _
    have hc : P.coeff 0 ≠ 0 := by
      intro h
      apply hP
      rw [P.eq_C_of_isEmpty, h, map_zero]
    have he (x : Fin 0 → A) : MvPolynomial.eval (fun i => value (x i)) P ≠ 0 := by
      rw [P.eq_C_of_isEmpty, MvPolynomial.eval_C]
      exact hc
    simp only [he, ite_false, mul_zero, Finset.sum_const_zero]
    positivity
  | succ n ih =>
    intro P hP μ hμ hmass hmax
    let Q := MvPolynomial.finSuccEquiv ℚ n P
    let d := Q.natDegree
    let L := Q.leadingCoeff
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
    have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdegree : L.totalDegree + d ≤ P.totalDegree := by
      exact MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P d (by
        change Q.coeff Q.natDegree ≠ 0
        exact hL)
    let μtail : Fin n → A → ℝ := fun i => μ i.succ
    let F (x : Fin n → A) :=
      if MvPolynomial.eval (fun i => value (x i)) L = 0 then (1 : ℝ) else 0
    have hinner (x : Fin n → A) :
        (∑ a : A, μ 0 a *
          (if MvPolynomial.eval (fun i => value ((Fin.cons a x : Fin (n + 1) → A) i)) P = 0 then 1 else 0)) ≤
            F x + (d : ℝ) * α := by
      by_cases hx : MvPolynomial.eval (fun i => value (x i)) L = 0
      · have hsum : (∑ a : A, μ 0 a *
            (if MvPolynomial.eval (fun i => value ((Fin.cons a x : Fin (n + 1) → A) i)) P = 0 then 1 else 0)) ≤ 1 := by
          apply le_trans ?_ (le_of_eq (hmass 0))
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · exact le_of_eq (mul_one _)
          · simpa only [mul_zero] using hμ 0 a
        exact hsum.trans (by
          simp only [F, hx, ite_true]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hα))
      · let q : Polynomial ℚ := Q.map (MvPolynomial.eval (fun i => value (x i)))
        have hqd : q.natDegree = d :=
          Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hx
        have hq : q ≠ 0 := by
          intro hz
          apply hx
          change (MvPolynomial.eval (fun i => value (x i))) (Q.coeff d) = 0
          rw [← Polynomial.coeff_map, show Q.map (MvPolynomial.eval (fun i => value (x i))) = q from rfl,
            hz, Polynomial.coeff_zero]
        have he (a : A) : MvPolynomial.eval (fun i => value ((Fin.cons a x : Fin (n + 1) → A) i)) P = q.eval (value a) := by
          have hc : (fun i => value ((Fin.cons a x : Fin (n + 1) → A) i)) =
              Fin.cons (value a) (fun i => value (x i)) := by
            funext i
            refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
          rw [hc, MvPolynomial.eval_eq_eval_mv_eval']
        simp_rw [he, mul_ite, mul_one, mul_zero]
        simpa only [F, hx, ite_false, zero_add, hqd] using
          weighted_univariate_roots_le value hinj q hq (μ 0) α hα (hmax 0)
    rw [sum_productPrior_cons]
    calc
      _ ≤ ∑ x : Fin n → A, productPrior μtail x * (F x + (d : ℝ) * α) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hinner x)
          (productPrior_nonneg μtail (fun i => hμ i.succ) x)
      _ = (∑ x : Fin n → A, productPrior μtail x * F x) + (d : ℝ) * α := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [productPrior_mass μtail (fun i => hmass i.succ), one_mul]
      _ ≤ (L.totalDegree : ℝ) * α + (d : ℝ) * α :=
        (add_le_add) (ih L hL μtail (fun i => hμ i.succ)
          (fun i => hmass i.succ) (fun i => hmax i.succ)) le_rfl
      _ ≤ _ := by
        rw [← add_mul, ← Nat.cast_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdegree) hα

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticCoincidences.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem prime_divisor_card_le (P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ P, p.Prime) (B K : ℝ) (hB : 0 < B)
    (hsize : ∀ p ∈ P, B ≤ Real.log (p : ℝ))
    (hlog : Real.log (n : ℝ) ≤ K * B) :
    ((P.filter fun p => p ∣ n).card : ℝ) ≤ K := by
  classical
  have hsum := sum_log_prime_divisors_le (P.filter fun p => p ∣ n) hn
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hlower : ((P.filter fun p => p ∣ n).card : ℝ) * B ≤
      ∑ p ∈ P.filter (fun p => p ∣ n), Real.log (p : ℝ) := by
    calc
      _ = ∑ _p ∈ P.filter (fun p => p ∣ n), B := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => hsize p (Finset.mem_filter.mp hp).1
  exact (mul_le_mul_iff_left₀ hB).mp (hlower.trans (hsum.trans hlog))


theorem prime_divisibility_prior_le (P : Finset ℕ) (ν : ℕ → ℝ)
    (β K : ℝ) (hβ : 0 ≤ β) (hν : ∀ p ∈ P, ν p ≤ β)
    (n : ℕ) (hcard : ((P.filter fun p => p ∣ n).card : ℝ) ≤ K) :
    (∑ p ∈ P, if p ∣ n then ν p else 0) ≤ K * β := by
  classical
  calc
    _ = ∑ p ∈ P.filter (fun p => p ∣ n), ν p := (Finset.sum_filter _ _).symm
    _ ≤ ∑ _p ∈ P.filter (fun p => p ∣ n), β :=
      Finset.sum_le_sum fun p hp => hν p (Finset.mem_filter.mp hp).1
    _ = ((P.filter fun p => p ∣ n).card : ℝ) * β := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hβ


theorem accidental_divisibility_le {X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : ∑ x, w x = 1)
    (P : Finset ℕ) (ν : ℕ → ℝ) (hνmass : ∑ p ∈ P, ν p = 1)
    (N : X → ℕ) (β K : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hν : ∀ p ∈ P, ν p ≤ β)
    (hcard : ∀ x, N x ≠ 0 → ((P.filter fun p => p ∣ N x).card : ℝ) ≤ K) :
    (∑ x, w x * ∑ p ∈ P, if p ∣ N x then ν p else 0) ≤
      (∑ x, w x * if N x = 0 then 1 else 0) + K * β := by
  classical
  have hpoint (x : X) : (∑ p ∈ P, if p ∣ N x then ν p else 0) ≤
      (if N x = 0 then 1 else 0) + K * β := by
    by_cases hx : N x = 0
    · simp only [hx, dvd_zero, ite_true, hνmass]
      exact le_add_of_nonneg_right (mul_nonneg hK hβ)
    · simp only [hx, ite_false, zero_add]
      exact prime_divisibility_prior_le P ν β K hβ hν (N x) (hcard x hx)
  calc
    _ ≤ ∑ x, w x * ((if N x = 0 then 1 else 0) + K * β) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]


theorem polynomial_prime_coincidence_le {A : Type*} [Fintype A] {n : ℕ}
    (value : A → ℚ) (hinj : Function.Injective value)
    (F : MvPolynomial (Fin n) ℚ) (hF : F ≠ 0)
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ i a, μ i a ≤ α)
    (P : Finset ℕ) (ν : ℕ → ℝ) (hνmass : ∑ p ∈ P, ν p = 1)
    (N : (Fin n → A) → ℕ)
    (hzero : ∀ x, N x = 0 ↔ MvPolynomial.eval (fun i => value (x i)) F = 0)
    (β K : ℝ) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hν : ∀ p ∈ P, ν p ≤ β)
    (hcard : ∀ x, N x ≠ 0 → ((P.filter fun p => p ∣ N x).card : ℝ) ≤ K) :
    (∑ x, productPrior μ x * ∑ p ∈ P, if p ∣ N x then ν p else 0) ≤
      (F.totalDegree : ℝ) * α + K * β := by
  classical
  refine (accidental_divisibility_le (productPrior μ) (productPrior_nonneg μ hμ)
    (productPrior_mass μ hmass) P ν hνmass N β K hβ hK hν hcard).trans ?_
  refine add_le_add ?_ le_rfl
  simp_rw [hzero]
  exact weighted_polynomial_roots_le value hinj α hα F hF μ hμ hmass hmax

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ResiduePopulationCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem nat_progression_population_card_le (S : Finset ℕ) (q D : ℕ) (hq : 0 < q)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ≤ D)
    (hcongr : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD q]) :
    (S.card : ℝ) ≤ (D : ℝ) / q + 2 := by
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := Finset.min'_mem _ _
    have hsub : S.erase a ⊆ (Finset.Ioc a (a + D)).filter (fun n => n ≡ a [MOD q]) := by
      intro b hb
      obtain ⟨hne, hbS⟩ := Finset.mem_erase.mp hb
      have hab : a ≤ b := Finset.min'_le S b hbS
      have hd := hdiam a ha b hbS
      rw [Nat.dist_eq_sub_of_le hab] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hcongr b hbS a ha⟩
    have hc : ((S.erase a).card : ℝ) ≤
        (((Finset.Ioc a (a + D)).filter (fun n => n ≡ a [MOD q])).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have he := (abs_le.mp (integer_interval_residue_error a (a + D) q a (by omega) hq)).2
    have hcard : (S.card : ℝ) = ((S.erase a).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one ha).symm
    rw [Nat.cast_add, add_sub_cancel_left] at he
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem nat_residue_population_card_le (S : Finset ℕ) (q D : ℕ) (hq : 0 < q)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ≤ D) :
    (S.card : ℝ) ≤ ((S.image (fun n : ℕ => (n : ZMod q))).card : ℝ) * ((D : ℝ) / q + 2) := by
  let R := S.image (fun n : ℕ => (n : ZMod q))
  have hf (r : ZMod q) : ((S.filter fun n : ℕ => (n : ZMod q) = r).card : ℝ) ≤ (D : ℝ) / q + 2 := by
    apply nat_progression_population_card_le _ q D hq
    · intro a ha b hb
      exact hdiam a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    · intro a ha b hb
      exact (ZMod.natCast_eq_natCast_iff a b q).mp
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have heq := Finset.card_eq_sum_card_image (fun n : ℕ => (n : ZMod q)) S
  calc
    (S.card : ℝ) = ∑ r ∈ R, ((S.filter fun n : ℕ => (n : ZMod q) = r).card : ℝ) := by
      exact_mod_cast heq
    _ ≤ ∑ _r ∈ R, ((D : ℝ) / q + 2) := Finset.sum_le_sum fun r _ => hf r
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteRootMesh.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem finite_root_mesh (S : Finset ℝ) (u v : ℝ) (huv : u ≤ v) :
    ∃ (s : ℕ → ℝ) (N : ℕ), Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧
      ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (s j) (s (j + 1)) := by
  let R := insert u (insert v (S.filter (fun r => r ∈ Set.Icc u v)))
  have hu : u ∈ R := by simp [R]
  have hv : v ∈ R := by simp [R]
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hmem (r : ℝ) (hr : r ∈ R) : r ∈ Set.Icc u v := by
    simp only [R, Finset.mem_insert, Finset.mem_filter] at hr
    rcases hr with rfl | rfl | ⟨_, hr⟩
    · exact ⟨le_rfl, huv⟩
    · exact ⟨huv, le_rfl⟩
    · exact hr
  let f := R.orderEmbOfFin rfl
  have hf0 : f ⟨0, hpos⟩ = u := by
    rw [Finset.orderEmbOfFin_zero rfl hpos]
    exact le_antisymm (Finset.min'_le R u hu)
      (hmem _ (Finset.min'_mem R _)).1
  have hflast : f ⟨R.card - 1, Nat.sub_lt hpos (by decide)⟩ = v := by
    rw [Finset.orderEmbOfFin_last rfl hpos]
    exact le_antisymm (hmem _ (Finset.max'_mem R _)).2 (Finset.le_max' R v hv)
  let N := R.card - 1
  let s := fun j : ℕ => f ⟨min j N, lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hs : Monotone s := by
    intro i j hij
    exact f.monotone (show min i N ≤ min j N from min_le_min hij le_rfl)
  have hs0 : s 0 = u := by simpa only [s, Nat.zero_min] using hf0
  have hsN : s N = v := by simpa only [s, min_self, N] using hflast
  refine ⟨s, N, hs, hs0, hsN, ?_, ?_⟩
  · have hcard : R.card ≤ S.card + 2 := by
      calc
        R.card ≤ (insert v (S.filter (fun r => r ∈ Set.Icc u v))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (S.filter (fun r => r ∈ Set.Icc u v)).card + 1 + 1 := by
          gcongr
          exact Finset.card_insert_le _ _
        _ ≤ S.card + 2 := by have := Finset.card_filter_le S (fun r => r ∈ Set.Icc u v); omega
    omega
  · intro j hj r hr hin
    have hjc : j < R.card := by omega
    have hj1c : j + 1 < R.card := by omega
    have he0 : s j = f ⟨j, hjc⟩ := by simp only [s, min_eq_left (by omega : j ≤ N)]
    have he1 : s (j + 1) = f ⟨j + 1, hj1c⟩ := by
      simp only [s, min_eq_left (by omega : j + 1 ≤ N)]
    have hrange : r ∈ Set.Icc u v :=
      ⟨(hs0 ▸ hs (Nat.zero_le j)).trans hin.1.le,
        hin.2.le.trans (hsN ▸ hs (by omega : j + 1 ≤ N))⟩
    have hrR : r ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hr, hrange⟩))
    let k := (R.orderIsoOfFin rfl).symm ⟨r, hrR⟩
    have hk : f k = r := congrArg Subtype.val ((R.orderIsoOfFin rfl).apply_symm_apply ⟨r, hrR⟩)
    have hleft : (⟨j, hjc⟩ : Fin R.card) < k := f.lt_iff_lt.mp (by rw [← he0, hk]; exact hin.1)
    have hright : k < (⟨j + 1, hj1c⟩ : Fin R.card) := f.lt_iff_lt.mp (by rw [← he1, hk]; exact hin.2)
    have hl : j < k.val := hleft
    have hr' : k.val < j + 1 := hright
    omega

theorem rootCellCode_eq_of_root_free (S : Finset ℝ) (a b x y : ℝ)
    (hfree : ∀ r ∈ S, r ∉ Set.Ioo a b)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    rootCellCode S x = rootCellCode S y := by
  funext r
  change compare x r.val = compare y r.val
  by_cases hr : r.val ≤ a
  · rw [compare_gt_iff_gt.mpr (hr.trans_lt hx.1), compare_gt_iff_gt.mpr (hr.trans_lt hy.1)]
  · have hb : b ≤ r.val := by
      by_contra hb
      exact hfree r.val r.property ⟨lt_of_not_ge hr, lt_of_not_ge hb⟩
    rw [compare_lt_iff_lt.mpr (hx.2.trans_le hb), compare_lt_iff_lt.mpr (hy.2.trans_le hb)]


theorem finite_log_root_mesh (S : Finset ℝ) (u v : ℝ) (huv : u ≤ v) :
    ∃ (s : ℕ → ℝ) (N : ℕ), Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧
      ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))) := by
  obtain ⟨x, N, hx, hx0, hxN, hN, hfree⟩ :=
    finite_root_mesh S (Real.exp u) (Real.exp v) (Real.exp_le_exp.mpr huv)
  have hpos (j : ℕ) : 0 < x j := by
    have hh := hx (Nat.zero_le j)
    rw [hx0] at hh
    exact (Real.exp_pos u).trans_le hh
  let s := fun j => Real.log (x j)
  refine ⟨s, N, ?_, ?_, ?_, hN, ?_⟩
  · intro i j hij
    exact Real.log_le_log (hpos i) (hx hij)
  · simp only [s, hx0, Real.log_exp]
  · simp only [s, hxN, Real.log_exp]
  · intro j hj r hr
    simpa only [s, Real.exp_log (hpos _)] using hfree j hj r hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticFrequencyTree.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def pairedFrequencyKernel (S : Finset ℤ) (D : ℝ)
    (root left right : S × S) : ℝ :=
  2 * D ^ 2 *
    (((reducedFrequency ((left.1 : ℤ).natAbs.gcd (right.1 : ℤ).natAbs) (root.1 : ℤ).natAbs).lcm
       (reducedFrequency ((left.2 : ℤ).natAbs.gcd (right.2 : ℤ).natAbs) (root.2 : ℤ).natAbs) : ℕ) : ℝ)⁻¹

theorem pairedFrequencyKernel_sum_le (S : Finset ℤ) (N : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ v ∈ S, ∀ w ∈ S, ((v.natAbs.gcd w.natAbs).divisors.card : ℝ) ≤ D)
    (left right : S × S) :
    (∑ root : S × S, pairedFrequencyKernel S D root left right) ≤
      8 * D ^ 4 * (1 + Real.log N) ^ 3 := by
  let g := (left.1 : ℤ).natAbs.gcd (right.1 : ℤ).natAbs
  let h := (left.2 : ℤ).natAbs.gcd (right.2 : ℤ).natAbs
  have hg : g ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (hS _ left.1.property).1))
  have hh : h ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (hS _ left.2.property).1))
  have hgd : (g.divisors.card : ℝ) ≤ D := hdiv _ left.1.property _ right.1.property
  have hhd : (h.divisors.card : ℝ) ≤ D := hdiv _ left.2.property _ right.2.property
  have hpair :
      (∑ s : S, ∑ t : S,
        (((reducedFrequency g (s : ℤ).natAbs).lcm (reducedFrequency h (t : ℤ).natAbs) : ℕ) : ℝ)⁻¹) =
      ∑ s ∈ S, ∑ t ∈ S,
        (((reducedFrequency g s.natAbs).lcm (reducedFrequency h t.natAbs) : ℕ) : ℝ)⁻¹ := by
    rw [Finset.sum_coe_sort S (fun s : ℤ => ∑ t : S,
      (((reducedFrequency g s.natAbs).lcm (reducedFrequency h (t : ℤ).natAbs) : ℕ) : ℝ)⁻¹)]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_coe_sort S (fun t : ℤ =>
      (((reducedFrequency g s.natAbs).lcm (reducedFrequency h t.natAbs) : ℕ) : ℝ)⁻¹)
  calc
    _ = 2 * D ^ 2 * (∑ s : S, ∑ t : S,
        (((reducedFrequency g (s : ℤ).natAbs).lcm (reducedFrequency h (t : ℤ).natAbs) : ℕ) : ℝ)⁻¹) := by
      simp only [pairedFrequencyKernel, Fintype.sum_prod_type, ← Finset.mul_sum, g, h]
    _ ≤ 2 * D ^ 2 * (4 * (g.divisors.card : ℝ) * h.divisors.card * (1 + Real.log N) ^ 3) := by
      rw [hpair]
      exact mul_le_mul_of_nonneg_left (signed_reducedFrequency_lcm_sum_le S S N g h hS hS hg hh)
        (by positivity)
    _ ≤ 2 * D ^ 2 * (4 * D * D * (1 + Real.log N) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlog : 0 ≤ (1 + Real.log N) ^ 3 := by
        have hbase := Real.log_natCast_nonneg N
        positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hgd (by norm_num)) hhd
          (Nat.cast_nonneg _) (by positivity)) hlog
    _ = _ := by ring

noncomputable def pairedFrequencyLeaf (S : Finset ℤ) (V : ℕ) (x : S × S) : ℝ :=
  if (x.1 : ℤ).natAbs ≤ V ∧ (x.2 : ℤ).natAbs ≤ V then 1 else 0

theorem pairedFrequencyLeaf_sum_le (S : Finset ℤ) (V : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0) :
    (∑ x : S × S, pairedFrequencyLeaf S V x) ≤ (2 * (V : ℝ)) ^ 2 := by
  let T := S.filter fun s => s.natAbs ≤ V
  have hT : ∀ s ∈ T, s ≠ 0 ∧ s.natAbs ≤ V := by
    intro s hs
    exact ⟨hS s (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  have hcard : (T.card : ℝ) ≤ 2 * V := by
    have hbound := sum_signed_magnitudes_le T V hT (fun _ => (1 : ℝ)) (by intros; norm_num)
    simpa using hbound
  have hsingle : (∑ s : S, if (s : ℤ).natAbs ≤ V then (1 : ℝ) else 0) = T.card := by
    rw [Finset.sum_coe_sort S (fun s : ℤ => if s.natAbs ≤ V then (1 : ℝ) else 0)]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, T]
  have hterm (x y : S) : pairedFrequencyLeaf S V (x, y) =
      (if (x : ℤ).natAbs ≤ V then (1 : ℝ) else 0) *
        (if (y : ℤ).natAbs ≤ V then (1 : ℝ) else 0) := by
    unfold pairedFrequencyLeaf
    split_ifs <;> simp_all
  calc
    _ = (T.card : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type, pow_two, ← hsingle, Finset.sum_mul_sum]
      simp only [hterm]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2


theorem arithmetic_frequency_tree_sum_le (S : Finset ℤ) (N V : ℕ) (D : ℝ)
    (hD : 0 ≤ D) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ v ∈ S, ∀ w ∈ S, ((v.natAbs.gcd w.natAbs).divisors.card : ℝ) ≤ D)
    (n : ℕ) :
    (∑ x : FrequencyTree (S × S) n,
      frequencyTreeWeight (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n x) ≤
      (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 * 2 ^ n) := by
  have hC : 0 ≤ 8 * D ^ 4 * (1 + Real.log N) ^ 3 := by
    have hlog := Real.log_natCast_nonneg N
    positivity
  have hmain := frequencyTree_sum_le (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V)
    (8 * D ^ 4 * (1 + Real.log N) ^ 3) (by intros; unfold pairedFrequencyKernel; positivity)
    (by intros; unfold pairedFrequencyLeaf; split_ifs <;> norm_num) hC
    (pairedFrequencyKernel_sum_le S N D hD hS hdiv) n
  apply hmain.trans
  have hleaf := pairedFrequencyLeaf_sum_le S V (fun s hs => (hS s hs).1)
  calc
    _ ≤ (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
        ((2 * (V : ℝ)) ^ 2) ^ (2 ^ n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun x _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num)
        hleaf _) (pow_nonneg hC _)
    _ = _ := by rw [← pow_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def permuteBulk {I A : Type*} (e : Equiv.Perm I) (x : I → A) : I → A :=
  x ∘ e.symm

def bulkArrayEquiv {I A : Type*} (e : Equiv.Perm I) : (I → A) ≃ (I → A) where
  toFun := permuteBulk e
  invFun := permuteBulk e.symm
  left_inv x := by funext i; simp [permuteBulk]
  right_inv x := by funext i; simp [permuteBulk]

noncomputable def identicalBulkPrior {I A : Type*} [Fintype I]
    (μ : A → ℝ) (x : I → A) : ℝ := ∏ i, μ (x i)

theorem identicalBulkPrior_permute {I A : Type*} [Fintype I]
    (μ : A → ℝ) (e : Equiv.Perm I) (x : I → A) :
    identicalBulkPrior μ (permuteBulk e x) = identicalBulkPrior μ x := by
  exact e.symm.prod_comp (fun i => μ (x i))

theorem bulk_value_product_permute {I A M : Type*} [Fintype I] [CommMonoid M]
    (h : A → M) (e : Equiv.Perm I) (x : I → A) :
    (∏ i, h (permuteBulk e x i)) = ∏ i, h (x i) :=
  e.symm.prod_comp (fun i => h (x i))

noncomputable def bulkSymmetrize {I A : Type*} [Fintype I] [DecidableEq I]
    (F : (I → A) → ℂ) (x : I → A) : ℂ :=
  (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ * ∑ e : Equiv.Perm I, F (permuteBulk e x)


theorem bulkSymmetrize_statistic {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : A → ℝ) (G F : (I → A) → ℂ)
    (hG : ∀ e x, G (permuteBulk e x) = G x) :
    (∑ x : I → A, (identicalBulkPrior μ x : ℂ) * G x * bulkSymmetrize F x) =
      ∑ x : I → A, (identicalBulkPrior μ x : ℂ) * G x * F x := by
  have hc : (Fintype.card (Equiv.Perm I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs (e : Equiv.Perm I) :
      (∑ x : I → A, (identicalBulkPrior μ x : ℂ) * G x * F (permuteBulk e x)) =
        ∑ x : I → A, (identicalBulkPrior μ x : ℂ) * G x * F x := by
    have h := (bulkArrayEquiv (A := A) e).sum_comp
      (fun x => (identicalBulkPrior μ x : ℂ) * G x * F x)
    simpa only [bulkArrayEquiv, Equiv.coe_fn_mk, identicalBulkPrior_permute, hG] using h
  unfold bulkSymmetrize
  simp only [Finset.mul_sum]
  simp_rw [show ∀ (x : I → A) (e : Equiv.Perm I),
    (identicalBulkPrior μ x : ℂ) * G x *
      ((Fintype.card (Equiv.Perm I) : ℂ)⁻¹ * F (permuteBulk e x)) =
    (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ *
      ((identicalBulkPrior μ x : ℂ) * G x * F (permuteBulk e x)) by intros; ring]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem bulkSymmetrize_cauchy {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (G F : (I → A) → ℂ) :
    ‖∑ x : I → A, (identicalBulkPrior μ x : ℂ) * G x * bulkSymmetrize F x‖ ^ 2 ≤
      (∑ x : I → A, identicalBulkPrior μ x * ‖G x‖ ^ 2) *
        ∑ x : I → A, identicalBulkPrior μ x * ‖bulkSymmetrize F x‖ ^ 2 := by
  have hp (x : I → A) : 0 ≤ identicalBulkPrior μ x :=
    Finset.prod_nonneg (fun i _ => hμ (x i))
  have hs (x : I → A) : Real.sqrt (identicalBulkPrior μ x) ^ 2 =
      identicalBulkPrior μ x := Real.sq_sqrt (hp x)
  have h := complex_pairing_sq_le
    (fun x : I → A => (Real.sqrt (identicalBulkPrior μ x) : ℂ) * G x)
    (fun x : I → A => (Real.sqrt (identicalBulkPrior μ x) : ℂ) * bulkSymmetrize F x)
  have hprod (x : I → A) :
      ((Real.sqrt (identicalBulkPrior μ x) : ℂ) * G x) *
        ((Real.sqrt (identicalBulkPrior μ x) : ℂ) * bulkSymmetrize F x) =
      (identicalBulkPrior μ x : ℂ) * G x * bulkSymmetrize F x := by
    have hcast := congrArg (fun t : ℝ => (t : ℂ)) (hs x)
    push_cast at hcast
    calc
      _ = ((Real.sqrt (identicalBulkPrior μ x) : ℂ) ^ 2) * G x * bulkSymmetrize F x := by ring
      _ = _ := by rw [hcast]
  simpa only [hprod, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs] using h

end Ostmann

end OAI

end
