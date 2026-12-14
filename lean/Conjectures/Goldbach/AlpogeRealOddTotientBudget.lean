import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OddBudget

open scoped Classical

theorem realOdd_twice_le (N : ℕ) [NeZero N] :
    2 * (Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
      (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)).card ≤
      (Finset.univ.filter (fun u : (ZMod N)ˣ => u ^ 2 = 1)).card := by
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
    (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)
  have sqS (χ : DirichletCharacter ℂ N) (hχ : χ ∈ S) : χ ^ 2 = 1 := by
    have realχ := (Finset.mem_filter.mp hχ).2.1
    have hi : χ⁻¹ = χ := by
      apply MulChar.ext'
      intro u
      rw [← MulChar.star_apply']
      apply Complex.ext <;> simp [realχ u]
    rw [sq]
    simpa only [hi] using inv_mul_cancel χ
  change 2 * S.card ≤ _
  rcases S.eq_empty_or_nonempty with hs | ⟨ψ, hψ⟩
  · simp [hs]
  let T := S.image (fun χ => ψ * χ)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp ht
    have bad := (Finset.mem_filter.mp hx).2.2
    rw [MulChar.mul_apply, (Finset.mem_filter.mp hψ).2.2, (Finset.mem_filter.mp hχ).2.2] at bad
    norm_num at bad
  have tc : T.card = S.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel h)
  have hc : 2 * S.card = (S ∪ T).card := by
    rw [Finset.card_union_of_disjoint dis, tc, two_mul]
  rw [hc]
  obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units ℂ N
  refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
  intro χ hχ
  have hs : χ ^ 2 = 1 := by
    rcases Finset.mem_union.mp hχ with h | h
    · exact sqS χ h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rw [mul_pow, sqS ψ hψ, sqS x hx, mul_one]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_pow, hs, map_one]⟩

end OddBudget

namespace OddBudget

open Finset

private def sqRoots (G : Type*) [Group G] [DecidableEq G] [Fintype G] : Finset G :=
  Finset.univ.filter (fun u : G => u ^ 2 = 1)

private theorem sqRoots_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    (sqRoots (ZMod (m*n))ˣ).card ≤ (sqRoots (ZMod m)ˣ).card * (sqRoots (ZMod n)ˣ).card := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans .prodUnits
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  have h : (e x)^2 = 1 := by
    rw [← map_pow, (Finset.mem_filter.mp hx).2, map_one]
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst h⟩,
      Finset.mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd h⟩⟩

private theorem sqRoots_two (k : ℕ) :
    (sqRoots (ZMod (2 ^ k))ˣ).card ≤ 4 := by
  classical
  let H := Subgroup.zpowers (-1 : (ZMod (2 ^ k))ˣ)
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
  have q : (sqRoots ((ZMod (2 ^ k))ˣ ⧸ H)).card ≤ 2 :=
    IsCyclic.card_pow_eq_one_le (by decide)
  have c : Fintype.card H ≤ 2 := card_zpowers_le _ (by decide) (by simp)
  refine le_trans ?_ (Nat.mul_le_mul q c)
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
  change (QuotientGroup.mk' H x)^2 = 1
  rw [← map_pow, (Finset.mem_filter.mp hx).2, map_one]

private theorem sqRoots_aux (N : ℕ) : ∀ [NeZero N],
    (sqRoots (ZMod N)ˣ).card ≤ (if 2 ∣ N then 2 else 1) * 2 ^ N.primeFactors.card := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro inst
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
    by_cases ht : p = 2
    · subst p
      rw [ite_eq_left (dvd_pow_self _ hk.ne')]
      exact sqRoots_two k
    · have :=  ZMod.isCyclic_units_of_prime_pow p hp ht k
      have h : (sqRoots (ZMod (p^k))ˣ).card ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide)
      split <;> omega
  | zero =>
    intro h
    exact (h.out rfl).elim
  | one =>
    intro inst
    have h := Finset.card_filter_le (Finset.univ : Finset (ZMod 1)ˣ)
      (fun x => x ^ 2 = 1)
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_one] at h
    simpa [sqRoots] using h
  | coprime a b ha hb hc ia ib =>
    intro inst
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]
    refine (sqRoots_mul hc).trans ((Nat.mul_le_mul ia ib).trans ?_)
    rw [mul_mul_mul_comm]
    simp only [Nat.prime_two.dvd_mul]
    by_cases h : 2 ∣ a
    · have hn : ¬ 2 ∣ b := fun h' => Nat.prime_two.not_dvd_one (by have t := Nat.dvd_gcd h h'; rw [hc.gcd_eq_one] at t; exact t)
      simp [h, hn]
    · simp [h]

theorem root_bound (N : ℕ) [NeZero N] :
    (Finset.univ.filter (fun u : (ZMod N)ˣ => u ^ 2 = 1)).card ≤ 2 * 2 ^ N.primeFactors.card := by
  exact (sqRoots_aux N).trans (Nat.mul_le_mul_right _ (by split <;> decide))

end OddBudget

namespace OddBudget

open Finset

set_option maxHeartbeats 800000 in
theorem totient_bound (N : ℕ) (_hN : 1 ≤ N) :
    N ≤ 8 * (2 ^ (N.primeFactors.card - 12)) * N.totient := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let f (p : ℕ) : ℚ := (17 / 16) * (1 - (p : ℚ)⁻¹)
  have small : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 := by
    norm_num [S, f, Finset.forall_mem_insert]
  have primes : ∀ p : Fin 17, (p.val).Prime → p.val ∈ S := by
    dsimp only [S]
    decide
  have big (p : ℕ) (hp : p ∈ N.primeFactors) (hs : p ∉ S) : 1 ≤ f p := by
    have hp17 : 17 ≤ p := by
      by_contra! h
      exact hs (primes ⟨p,h⟩ (Nat.prime_of_mem_primeFactors hp))
    have hinv := inv_anti₀ (by norm_num : (0:ℚ) < 17)
      (show (17:ℚ) ≤ p by exact_mod_cast hp17)
    dsimp only [f]
    linarith
  have lower : (17 / 16 : ℚ)^12 / 8 ≤ ∏ p ∈ N.primeFactors, f p := by
    calc
      _ ≤ ∏ p ∈ S, f p := by norm_num [S, f, Finset.prod_insert]
      _ ≤ ∏ p ∈ S ∩ N.primeFactors, f p :=
        Finset.prod_le_prod_of_subset_of_le_one₀ inter_subset_left
          (fun p hp => (small p hp).1) (fun p hp _ => (small p hp).2)
      _ ≤ ∏ p ∈ N.primeFactors, f p :=
        Finset.prod_le_prod_of_subset_of_one_le₀ inter_subset_right
          (fun p hp => (small p (mem_inter.mp hp).1).1)
          (fun p hp h => big p hp (fun hs => h (mem_inter.mpr ⟨hs,hp⟩)))
  have power (k : ℕ) : (17 / 16 : ℚ)^k ≤ (17 / 16 : ℚ)^12 * 2^(k-12) := by
    calc
      _ ≤ (17 / 16 : ℚ)^(12 + (k-12)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [pow_add]; gcongr; norm_num
  have step := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℚ) N)
  simp only [f, prod_mul_distrib, prod_const] at step
  rw [mul_left_comm (N : ℚ) _ _, ← Nat.totient_eq_mul_prod_factors] at step
  have h := step.trans (mul_le_mul_of_nonneg_right (power N.primeFactors.card)
    (Nat.cast_nonneg (α:=ℚ) N.totient))
  have result : (N:ℚ) ≤ 8 * (2 ^ (N.primeFactors.card - 12)) * (N.totient:ℚ) := by
    linarith only [h]
  exact_mod_cast result

end OddBudget

namespace OddBudget
open Finset

private theorem modulus_size (N : ℕ) (hN : 625001627654 ≤ N) :
    2 ^ 39 * 16 ^ (N.primeFactors.card - 12) ≤ N := by
  by_cases h : N.primeFactors.card ≤ 12
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    omega
  let S := N.primeFactors
  let T := Nat.primesLE 16
  have tc : T.card = 6 := by decide
  have tp : ∏ p ∈ T, p = 30030 := by decide
  have hs : 17 ^ (S \ T).card ≤ ∏ p ∈ S \ T, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hp
    by_contra! bad
    exact b (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors a⟩)
  have ht : (∏ p ∈ T \ S, p) ≤ 17 ^ (T \ S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1.trans (by decide)
  have prodEq : (∏ p ∈ S \ T, p) * (∏ p ∈ T, p) =
      (∏ p ∈ T \ S, p) * (∏ p ∈ S, p) := by
    have a := Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.subset_union_right (s₁ := S) (s₂ := T))
    have b := Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.subset_union_left (s₁ := S) (s₂ := T))
    simpa using a.trans b.symm
  have c : (S \ T).card = (T \ S).card + (6 + (N.primeFactors.card - 12)) := by
    have u := Finset.card_sdiff_add_card S T
    have v := Finset.card_sdiff_add_card T S
    rw [Finset.union_comm] at v
    change ¬ S.card ≤ 12 at h
    change (S \ T).card = (T \ S).card + (6 + (S.card - 12))
    omega
  have lower : 17 ^ (S \ T).card * 30030 ≤ 17 ^ (T \ S).card * N := calc
    _ ≤ (∏ p ∈ S \ T, p) * (∏ p ∈ T, p) := by rw [tp]; gcongr
    _ = _ := prodEq
    _ ≤ _ := Nat.mul_le_mul ht (Nat.le_of_dvd (by omega) N.prod_primeFactors_dvd)
  rw [c, pow_add, mul_assoc] at lower
  apply le_trans _ (Nat.le_of_mul_le_mul_left lower (by positivity))
  rw [pow_add, mul_right_comm]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

end OddBudget

namespace OddBudget

private theorem log_estimate (n : ℝ) (s : ℕ) (hn : 2 ^ 39 * 16 ^ s ≤ n) :
    2 ^ 29 * 4 ^ s * (Real.log n) ^ 2 ≤ n := by
  let x := n / 2 ^ 39
  have hx : (16 : ℝ)^s ≤ x := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2^39)).2
    rwa [mul_comm]
  have h1 : 1 ≤ x := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16)).trans hx
  have xpos : 0 < x := by linarith
  have nx : n = 2 ^ 39 * x := by dsimp [x]; ring
  have hlog : Real.log n = 39 * Real.log 2 + Real.log x := by
    conv_lhs => rw [nx, Real.log_mul (by norm_num) xpos.ne', Real.log_pow]
    norm_num
  have hy := Real.one_le_sqrt.mpr h1
  have hz := Real.one_le_sqrt.mpr hy
  have h4 : (4:ℝ)^s ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) xpos.le).mpr
    rw [← pow_mul, mul_comm s, pow_mul]
    norm_num
    exact hx
  have log_upper : Real.log n ≤ 32 * Real.sqrt (Real.sqrt x) := by
    have a := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt x) by positivity)
    rw [Real.log_sqrt (by positivity), Real.log_sqrt xpos.le] at a
    linarith only [a, hz, hlog, Real.log_two_lt_d9]
  have nn : 0 ≤ Real.log n := by
    apply Real.log_nonneg
    rw [nx]
    linarith only [h1]
  calc
    _ ≤ 2 ^ 29 * Real.sqrt x * (32 * Real.sqrt (Real.sqrt x)) ^ 2 := by gcongr
    _ = n := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_assoc, ← mul_assoc (Real.sqrt x),
        mul_comm (Real.sqrt x) ((32:ℝ)^2), mul_assoc ((32:ℝ)^2), ← sq, Real.sq_sqrt xpos.le]
      linarith only [nx]

end OddBudget

theorem Conjectures.Goldbach.AlpogeRealOddTotientBudget : (by
  classical
  exact
    ∀ N : ℕ, 625001627654 ≤ N → Even N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let realOdd := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)
        (2/(N.totient : ℝ)) * ((realOdd.card : ℝ) * (4*Real.log N)^2) ≤ (1/512 : ℝ)) := by
  intro N hN _ inst
  classical
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
    (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)
  change (2 / (N.totient : ℝ)) * ((S.card : ℝ) * (4 * Real.log N)^2) ≤ (1/512 : ℝ)
  let s := N.primeFactors.card - 12
  have bound : S.card ≤ 2 ^ N.primeFactors.card :=
    Nat.le_of_mul_le_mul_left ((OddBudget.realOdd_twice_le N).trans (OddBudget.root_bound N)) (by decide)
  have card : (S.card : ℝ) ≤ 2 ^ 12 * 2 ^ s := by
    exact_mod_cast bound.trans (show 2 ^ N.primeFactors.card ≤ 2 ^ 12 * 2 ^ s by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega))
  have size : (2:ℝ)^39 * 16 ^ s ≤ N := by
    exact_mod_cast OddBudget.modulus_size N hN
  have phi : (N:ℝ) ≤ 8 * 2 ^ s * (N.totient:ℝ) := by
    exact_mod_cast OddBudget.totient_bound N (by omega)
  have hpos : 0 < (N.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num), one_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8 * 2 ^ s by positivity)
  calc
    _ ≤ 8 * 2 ^ s * (2 * (2 ^ 12 * 2 ^ s * (4 * Real.log N)^2) * 512) := by gcongr
    _ = 2 ^ 29 * 4 ^ s * (Real.log N) ^ 2 := by
      rw [show (4:ℝ) ^ s = (2 ^ s) ^ 2 by rw [← pow_mul, mul_comm s, pow_mul]; norm_num]
      ring
    _ ≤ _ := (OddBudget.log_estimate N s size).trans phi
