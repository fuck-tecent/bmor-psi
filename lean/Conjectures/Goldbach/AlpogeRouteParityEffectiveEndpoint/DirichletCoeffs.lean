import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AlpogeRouteParityEffectiveEndpointDirichletCoeffsAux

open scoped Classical Topology
open Complex Finset Filter

noncomputable def Delta (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

noncomputable def A (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2

noncomputable def B (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

noncomputable def E (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, B p z) *
    (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)

noncomputable def oddTail (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ p ∉ s then A p z else 1

-- Elementary real Finset product helpers

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hps (hfa.trans hfga)

private lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_real (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => by norm_num) hf

private lemma prod_le_prod_subset_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => by linarith [h1 i (hst hi)]
  have hsd_ge1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real fun i hi => h1 i (Finset.mem_sdiff.mp hi).1
  exact le_mul_of_one_le_left hs_nn hsd_ge1

-- Part 1: Algebraic local identities and Euler product factorization

private lemma norm_cpow_neg_le {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)

private lemma norm_nat_sub_one {p : ℕ} (hp : 1 ≤ p) :
    ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
  have h1 : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_of_nonneg]
  have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

private lemma norm_A_sub_one_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A p z - 1‖ ≤ 4 / ((p : ℝ) - 1) ^ 2 := by
  unfold A
  have hsub : 1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 - 1 =
      -(((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2) := by ring
  rw [hsub, norm_neg, norm_pow, norm_div, norm_nat_sub_one (show 1 ≤ p by omega)]
  have h1 : ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := by
    calc
      ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith [norm_cpow_neg_le (show 1 ≤ p by omega) hz]
      _ = 2 := by norm_num
  have hden : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [div_pow]
  gcongr
  nlinarith [norm_nonneg (1 - (p : ℂ) ^ (-z))]

private lemma nat_cpow_mul (a b : ℕ) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ (-z) = (a : ℂ) ^ (-z) * (b : ℂ) ^ (-z) := by
  rw [Nat.cast_mul]
  have h1 : (a : ℂ) = ((a : ℝ) : ℂ) := by norm_cast
  have h2 : (b : ℂ) = ((b : ℝ) : ℂ) := by norm_cast
  rw [h1, h2, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← h1, ← h2]

private lemma nat_cpow_sq (p : ℕ) (z : ℂ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-z) = ((p : ℂ) ^ (-z)) ^ 2 := by
  rw [sq, nat_cpow_mul, sq]

private lemma nat_cpow_cube (p : ℕ) (z : ℂ) :
    ((p ^ 3 : ℕ) : ℂ) ^ (-z) = ((p : ℂ) ^ (-z)) ^ 3 := by
  rw [show p ^ 3 = p * (p * p) by ring, nat_cpow_mul, nat_cpow_mul]
  ring

private lemma A_poly_expansion {p : ℕ} (hp : 2 ≤ p) (z : ℂ) :
    A p z =
      (((1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) +
      ((2 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-z) +
      ((-1 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-z) := by
  unfold A
  rw [nat_cpow_sq]
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) = 1 := sub_eq_zero.mp h
    have : p = 1 := by exact_mod_cast this
    omega
  push_cast
  field_simp [hp1]
  ring

private lemma A_two_poly (z : ℂ) :
    A 2 z = (2 : ℂ) * (2 : ℂ) ^ (-z) + (-1 : ℂ) * (4 : ℂ) ^ (-z) := by
  unfold A
  rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num]
  have h4 : (4 : ℂ) ^ (-z) = ((2 : ℂ) ^ (-z)) ^ 2 := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using nat_cpow_sq 2 z
  rw [h4]
  norm_num
  ring

private lemma A_sub_cpow_mul_B_poly {p : ℕ} (hp : 2 ≤ p) (z : ℂ) :
    A p z - (p : ℂ) ^ (-z) * B p z =
      (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) * (1 : ℂ) ^ (-z) +
      ((-((p : ℝ) + 1) / ((p : ℝ) - 1) : ℝ) : ℂ) * (p : ℂ) ^ (-z) +
      ((1 / ((p : ℝ) - 1) : ℝ) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-z) := by
  unfold A B
  rw [nat_cpow_sq, Complex.one_cpow]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) = 1 := sub_eq_zero.mp h
    have : p = 1 := by exact_mod_cast this
    omega
  have hw0 : (p : ℂ) ^ (-z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have hden : (1 : ℂ) - 1 / (p : ℂ) = ((p : ℂ) - 1) / (p : ℂ) := by field_simp [hp0]
  have hpow1 : (p : ℂ) ^ (-1 + z) = (p : ℂ)⁻¹ * ((p : ℂ) ^ (-z))⁻¹ := by
    rw [Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, Complex.cpow_neg, inv_inv]
  have hpow2 : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  rw [hden, hpow1, hpow2]
  push_cast
  field_simp [hp0, hp1, hw0]
  ring

private lemma A_two_sub_four_poly (z : ℂ) :
    A 2 z - (4 : ℂ) ^ (-z) * B 2 z =
      (4 : ℂ) * (2 : ℂ) ^ (-z) + (-6 : ℂ) * (4 : ℂ) ^ (-z) + (2 : ℂ) * (8 : ℂ) ^ (-z) := by
  unfold A B
  rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num]
  have h4 : (4 : ℂ) ^ (-z) = ((2 : ℂ) ^ (-z)) ^ 2 := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using nat_cpow_sq 2 z
  have h8 : (8 : ℂ) ^ (-z) = ((2 : ℂ) ^ (-z)) ^ 3 := by
    simpa [show (2 : ℕ) ^ 3 = 8 by norm_num] using nat_cpow_cube 2 z
  rw [h4, h8]
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have hw0 : (2 : ℂ) ^ (-z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h20)
  have hpow1 : (2 : ℂ) ^ (-1 + z) = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ (-z))⁻¹ := by
    rw [Complex.cpow_add _ _ h20, Complex.cpow_neg_one, Complex.cpow_neg, inv_inv]
  have hpow2 : (2 : ℂ) ^ (-1 - z) = (2 : ℂ)⁻¹ * (2 : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h20, Complex.cpow_neg_one]
  rw [hpow1, hpow2]
  field_simp [hw0]
  ring

private lemma B_at_one (p : ℕ) : B p 1 = 0 := by
  unfold B
  norm_num

private lemma E_at_one_eq_zero {q : ℕ} (hq : 3 ≤ q) : E q 1 = 0 := by
  unfold E
  have hne : q.primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  rcases hne with ⟨p, hp⟩
  have hprod : (∏ r ∈ q.primeFactors, B r 1) = 0 :=
    Finset.prod_eq_zero hp (B_at_one p)
  rw [hprod, zero_mul]

-- Part 2: Multipliability, tprod splitting, and divisor-sum factorization

private lemma multipliable_A_cond (P : ℕ → Prop) [DecidablePred P] {z : ℂ} (hz : 0 ≤ z.re) :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ P p then A p z else 1) := by
  have hs : Summable (fun p : ℕ => (16 : ℝ) / (p : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 16
  have hn : Summable (fun p : ℕ => ‖(if Nat.Prime p ∧ P p then A p z else 1) - 1‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    split_ifs with h
    · have hp2 : 2 ≤ p := h.1.two_le
      have h1 := norm_A_sub_one_le hp2 hz
      have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hden1 : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hden2 : 0 < (p : ℝ) ^ 2 := by nlinarith
      refine h1.trans ?_
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    · simp only [sub_self, norm_zero]
      positivity
  have hm := multipliable_one_add_of_summable hn
  simpa only [add_sub_cancel] using hm

private lemma tprod_split_finset {α : Type*} [CommMonoid α] [TopologicalSpace α]
    [T2Space α] [ContinuousMul α] {f : ℕ → α} (s : Finset ℕ) (hf : Multipliable f)
    (hg : Multipliable (fun p : ℕ => if p ∈ s then 1 else f p)) :
    (∏' p : ℕ, f p) = (∏ p ∈ s, f p) * (∏' p : ℕ, if p ∈ s then 1 else f p) := by
  have h1 : Tendsto (fun t : Finset ℕ => ∏ p ∈ t, f p) atTop (nhds (∏' p : ℕ, f p)) := hf.hasProd
  have h2 : Tendsto (fun t : Finset ℕ =>
      (∏ p ∈ s, f p) * ∏ p ∈ t, if p ∈ s then 1 else f p)
      atTop (nhds ((∏ p ∈ s, f p) * ∏' p : ℕ, if p ∈ s then 1 else f p)) :=
    hg.hasProd.const_mul (∏ p ∈ s, f p)
  apply tendsto_nhds_unique h1
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have hsplit : (∏ p ∈ t, if p ∈ s then 1 else f p) = ∏ p ∈ t \ s, f p := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    congr 1
    ext p
    simp [Finset.mem_filter, Finset.mem_sdiff]
  rw [hsplit, mul_comm, Finset.prod_sdiff ht]

private lemma E_one_eq (z : ℂ) (hz : 0 ≤ z.re) :
    E 1 z = A 2 z * oddTail ∅ z := by
  unfold E oddTail
  simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
  have hf : Multipliable (fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ 1 then A p z else 1) := by
    convert multipliable_A_cond (fun p => ¬ p ∣ 1) hz using 1
  have hfun : (fun p : ℕ =>
      if p ∈ ({2} : Finset ℕ) then 1 else if Nat.Prime p ∧ ¬ p ∣ 1 then A p z else 1) =
      (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ (∅ : Finset ℕ) then A p z else 1) := by
    funext p
    by_cases hp2 : p = 2
    · subst hp2; simp
    · simp only [Finset.mem_singleton, hp2, ite_false, Finset.notMem_empty, not_false_eq_true,
        and_true]
      by_cases hpr : Nat.Prime p
      · have hgt : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
        have hnd : ¬ p ∣ 1 := by
          intro h; have := Nat.le_of_dvd (by omega) h; have := hpr.two_le; omega
        simp [hpr, hgt, hnd]
      · simp [hpr]
  have hg : Multipliable (fun p : ℕ =>
      if p ∈ ({2} : Finset ℕ) then 1 else if Nat.Prime p ∧ ¬ p ∣ 1 then A p z else 1) := by
    rw [hfun]
    convert multipliable_A_cond (fun p => 2 < p ∧ p ∉ (∅ : Finset ℕ)) hz using 1
  rw [tprod_split_finset ({2} : Finset ℕ) hf hg, hfun]
  congr 1
  simp [Nat.prime_two]

private lemma E_eq_oddTail_mul {N q : ℕ} (hN : 2 ≤ N) (hq : q ∈ N.divisors)
    {z : ℂ} (hz : 0 ≤ z.re) :
    let S := N.primeFactors.filter (fun p => 2 < p)
    E q z = oddTail S z *
      ((if 2 ∣ q then B 2 z else A 2 z) * ∏ p ∈ S, if p ∣ q then B p z else A p z) := by
  intro S
  have hq_dvd : q ∣ N := Nat.dvd_of_mem_divisors hq
  have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hq).ne'
  have hN0 : N ≠ 0 := by omega
  have h2notS : 2 ∉ S := by simp [S]
  let S2 : Finset ℕ := insert 2 S
  have hf : Multipliable (fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) := by
    convert multipliable_A_cond (fun p => ¬ p ∣ q) hz using 1
  have hfun : (fun p : ℕ =>
      if p ∈ S2 then 1 else if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) =
      (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ S then A p z else 1) := by
    funext p
    by_cases hp2 : p = 2
    · subst hp2; simp [S2]
    · by_cases hpS : p ∈ S
      · simp [S2, hp2, hpS]
      · simp only [S2, Finset.mem_insert, hp2, hpS, or_self, ite_false, not_false_eq_true, and_true]
        by_cases hpr : Nat.Prime p
        · have hgt : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
          have hndN : ¬ p ∣ N := by
            intro hd
            exact hpS (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd, hN0⟩, hgt⟩)
          have hndq : ¬ p ∣ q := fun hd => hndN (hd.trans hq_dvd)
          simp [hpr, hgt, hndq]
        · simp [hpr]
  have hg : Multipliable (fun p : ℕ =>
      if p ∈ S2 then 1 else if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) := by
    rw [hfun]
    convert multipliable_A_cond (fun p => 2 < p ∧ p ∉ S) hz using 1
  have htprod : (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) =
      (∏ p ∈ S2, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) * oddTail S z := by
    have hsp := tprod_split_finset S2 hf hg
    rw [hfun] at hsp
    exact hsp
  have hS2_prod : (∏ p ∈ S2, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1) =
      (if ¬ 2 ∣ q then A 2 z else 1) * ∏ p ∈ S, if ¬ p ∣ q then A p z else 1 := by
    rw [Finset.prod_insert h2notS]
    congr 1
    · simp [Nat.prime_two]
    · apply Finset.prod_congr rfl
      intro p hp
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      simp [hpr]
  have hqpf : (∏ p ∈ q.primeFactors, B p z) =
      (if 2 ∣ q then B 2 z else 1) * ∏ p ∈ S, if p ∣ q then B p z else 1 := by
    have hsub : q.primeFactors ⊆ S2 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdq := Nat.dvd_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · simp [S2, hp2]
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact Nat.mem_primeFactors.mpr ⟨hpr, hdq.trans hq_dvd, hN0⟩
        · exact lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
    have h1 : (∏ p ∈ q.primeFactors, B p z) =
        ∏ p ∈ S2, if p ∈ q.primeFactors then B p z else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hsub h, h⟩, And.right⟩
    rw [h1, Finset.prod_insert h2notS]
    congr 1
    · by_cases h2q : 2 ∣ q
      · simp [Nat.mem_primeFactors, Nat.prime_two, h2q, hq0]
      · simp [Nat.mem_primeFactors, h2q]
    · apply Finset.prod_congr rfl
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      by_cases hpq : p ∣ q
      · simp [Nat.mem_primeFactors, hpr, hpq, hq0]
      · simp [Nat.mem_primeFactors, hpq]
  have hcombine :
      ((if 2 ∣ q then B 2 z else 1) * ∏ p ∈ S, if p ∣ q then B p z else 1) *
        ((if ¬ 2 ∣ q then A 2 z else 1) * ∏ p ∈ S, if ¬ p ∣ q then A p z else 1) =
      (if 2 ∣ q then B 2 z else A 2 z) * ∏ p ∈ S, if p ∣ q then B p z else A p z := by
    have h2 : (if 2 ∣ q then B 2 z else 1) * (if ¬ 2 ∣ q then A 2 z else 1) =
        if 2 ∣ q then B 2 z else A 2 z := by
      by_cases h2q : 2 ∣ q <;> simp [h2q]
    have hS : (∏ p ∈ S, if p ∣ q then B p z else 1) *
        (∏ p ∈ S, if ¬ p ∣ q then A p z else 1) =
        ∏ p ∈ S, if p ∣ q then B p z else A p z := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      by_cases hpq : p ∣ q <;> simp [hpq]
    calc
      ((if 2 ∣ q then B 2 z else 1) * ∏ p ∈ S, if p ∣ q then B p z else 1) *
          ((if ¬ 2 ∣ q then A 2 z else 1) * ∏ p ∈ S, if ¬ p ∣ q then A p z else 1)
        = ((if 2 ∣ q then B 2 z else 1) * (if ¬ 2 ∣ q then A 2 z else 1)) *
          ((∏ p ∈ S, if p ∣ q then B p z else 1) *
            (∏ p ∈ S, if ¬ p ∣ q then A p z else 1)) := by ring
      _ = _ := by rw [h2, hS]
  unfold E
  rw [htprod, hS2_prod, hqpf]
  calc
    ((if 2 ∣ q then B 2 z else 1) * ∏ p ∈ S, if p ∣ q then B p z else 1) *
        (((if ¬ 2 ∣ q then A 2 z else 1) * ∏ p ∈ S, if ¬ p ∣ q then A p z else 1) *
          oddTail S z)
      = oddTail S z *
        (((if 2 ∣ q then B 2 z else 1) * ∏ p ∈ S, if p ∣ q then B p z else 1) *
          ((if ¬ 2 ∣ q then A 2 z else 1) * ∏ p ∈ S, if ¬ p ∣ q then A p z else 1)) := by ring
    _ = _ := by rw [hcombine]

private lemma Delta_one : Delta 1 = 1 := by unfold Delta; norm_num
private lemma Delta_two : Delta 2 = 0 := by
  unfold Delta; simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
private lemma Delta_of_not_dvd_two {q : ℕ} (h : ¬ 2 ∣ q) :
    Delta q = (ArithmeticFunction.moebius q : ℂ) := by unfold Delta; simp [h]

private lemma Delta_of_two_dvd_not_four {q : ℕ} (h2 : 2 ∣ q) (h4 : ¬ 4 ∣ q) :
    Delta q = 0 := by
  rcases h2 with ⟨m, rfl⟩
  have hm2 : ¬ 2 ∣ m := fun ⟨k, hk⟩ => h4 ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm2
  unfold Delta
  simp only [dvd_mul_right, ite_true]
  rw [Nat.mul_div_cancel_left m (by omega : 0 < 2)]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast; ring

private lemma Delta_of_four_dvd_not_eight {q : ℕ} (h4 : 4 ∣ q) (h8 : ¬ 8 ∣ q) :
    Delta q = -(ArithmeticFunction.moebius (q / 4) : ℂ) := by
  rcases h4 with ⟨m, rfl⟩
  have hm2 : ¬ 2 ∣ m := fun ⟨k, hk⟩ => h8 ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm2
  have hnsq : ¬ Squarefree (4 * m) := by
    intro hsq
    have := hsq 2 (show 2 * 2 ∣ 4 * m by omega)
    exact (by norm_num : ¬ IsUnit (2 : ℕ)) this
  have h2dvd : 2 ∣ 4 * m := ⟨2 * m, by omega⟩
  have hdiv2 : 4 * m / 2 = 2 * m := by omega
  have hdiv4 : 4 * m / 4 = m := by omega
  unfold Delta
  simp only [h2dvd, ite_true]
  rw [hdiv2, hdiv4, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast; ring

private lemma Delta_of_eight_dvd {q : ℕ} (h8 : 8 ∣ q) : Delta q = 0 := by
  rcases h8 with ⟨m, rfl⟩
  have hnsq1 : ¬ Squarefree (8 * m) := by
    intro hsq
    have := hsq 2 (show 2 * 2 ∣ 8 * m by omega)
    exact (by norm_num : ¬ IsUnit (2 : ℕ)) this
  have hnsq2 : ¬ Squarefree (8 * m / 2) := by
    intro hsq
    have hdiv : 8 * m / 2 = 4 * m := by omega
    rw [hdiv] at hsq
    have := hsq 2 (show 2 * 2 ∣ 4 * m by omega)
    exact (by norm_num : ¬ IsUnit (2 : ℕ)) this
  unfold Delta
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq1]
  split_ifs
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq2]; simp
  · simp

private lemma prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) {q : ℕ}
    (hq : Nat.Prime q) : q ∣ (∏ p ∈ T, p) ↔ q ∈ T := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, iff_false]
    intro hd; have := Nat.le_of_dvd (by omega) hd; have := hq.two_le; omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.mem_insert, hq.dvd_mul]
    rw [Nat.prime_dvd_prime_iff_eq hq (hT a (Finset.mem_insert_self a s)),
      ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))]

private lemma prod_primes_not_dvd_two {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p ∧ 2 < p) :
    ¬ 2 ∣ ∏ p ∈ T, p := by
  rw [prod_primes_dvd_iff (fun p hp => (hT p hp).1) Nat.prime_two]
  intro h2; have := (hT 2 h2).2; omega

private lemma prod_primes_dvd_N {N : ℕ} {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    (∏ p ∈ T, p) ∣ N := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haN : a ∈ N.primeFactors := hT (Finset.mem_insert_self a s)
    have hsN : s ⊆ N.primeFactors := fun p hp => hT (Finset.mem_insert_of_mem hp)
    have ha_prime : Nat.Prime a := Nat.prime_of_mem_primeFactors haN
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine ha_prime.coprime_iff_not_dvd.mpr ?_
      rw [prod_primes_dvd_iff (fun p hp => Nat.prime_of_mem_primeFactors (hsN hp)) ha_prime]
      exact ha
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors haN) (ih hsN)

private lemma moebius_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℂ) = (-1 : ℂ) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_p : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine ha_p.coprime_iff_not_dvd.mpr ?_
      rw [prod_primes_dvd_iff hs_p ha_p]
      exact ha
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha_p]
    push_cast; rw [ih hs_p]

private lemma cpow_prod_nat (T : Finset ℕ) (z : ℂ) :
    ((∏ p ∈ T, p : ℕ) : ℂ) ^ (-z) = ∏ p ∈ T, (p : ℂ) ^ (-z) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, nat_cpow_mul, ih]

private lemma prod_primeFactors_of_sqfree {m : ℕ} (hm : Squarefree m) :
    (∏ p ∈ m.primeFactors, p) = m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  conv_rhs => rw [← hfac]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hm0
    (Nat.dvd_of_mem_primeFactors hp)
  have h2 : m.factorization p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsq : p * p ∣ m := by
      rw [← pow_two]
      exact (pow_dvd_pow p hgt).trans (Nat.ordProj_dvd m p)
    exact hpr.ne_one (Nat.isUnit_iff.mp (hm p hsq))
  rw [le_antisymm h2 h1, pow_one]

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).primeFactors = T := by
  ext q
  have hne : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hT p hp).ne_zero)
  rw [Nat.mem_primeFactors]
  exact ⟨fun ⟨hq, hd, _⟩ => (prod_primes_dvd_iff hT hq).mp hd,
    fun hq => ⟨hT q hq, Finset.dvd_prod_of_mem _ hq, hne⟩⟩

private lemma filter_ge_three_sum_eq_factored {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : 0 ≤ z.re) :
    let S := N.primeFactors.filter (fun p => 2 < p)
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-z) * E q z) =
      oddTail S z *
        (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) *
        (∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)) -
      A 2 z * oddTail ∅ z := by
  intro S
  have hN0 : N ≠ 0 := by omega
  have h1mem : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N, hN0⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not N.divisors (fun q => 3 ≤ q)
    (fun q => Delta q * (q : ℂ) ^ (-z) * E q z)
  have hrem : (∑ q ∈ N.divisors.filter (fun q => ¬ 3 ≤ q),
      Delta q * (q : ℂ) ^ (-z) * E q z) = E 1 z := by
    have hsub : N.divisors.filter (fun q => ¬ 3 ≤ q) ⊆ ({1, 2} : Finset ℕ) := by
      intro q hq
      have hq1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq).1
      have hq2 := (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h1in : 1 ∈ N.divisors.filter (fun q => ¬ 3 ≤ q) :=
      Finset.mem_filter.mpr ⟨h1mem, by omega⟩
    rw [Finset.sum_subset hsub]
    · simp [Delta_one, Delta_two]
    · intro q hq hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact absurd h1in hnot
      · simp [Delta_two]
  have hge3 : (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-z) * E q z) =
      (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) - E 1 z := by
    linear_combination hsplit - hrem
  rw [hge3, E_one_eq z hz]
  congr 1
  have hS_sub : S ⊆ N.primeFactors := Finset.filter_subset _ _
  have hS_pr : ∀ p ∈ S, Nat.Prime p ∧ 2 < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  let g : ℕ → ℂ := fun q =>
    Delta q * (q : ℂ) ^ (-z) *
      ((if 2 ∣ q then B 2 z else A 2 z) * ∏ p ∈ S, if p ∣ q then B p z else A p z)
  have hstep1 : (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) =
      oddTail S z * ∑ q ∈ N.divisors, g q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [E_eq_oddTail_mul hN hq hz]
    dsimp only [g]; ring
  rw [hstep1, mul_assoc]; congr 1
  let P_odd : Finset ℕ := S.powerset.image (fun T => ∏ p ∈ T, p)
  let P_even : Finset ℕ := if 4 ∣ N then S.powerset.image (fun T => 4 * ∏ p ∈ T, p) else ∅
  have hP_odd_sub : P_odd ⊆ N.divisors := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨T, hT, rfl⟩
    exact Nat.mem_divisors.mpr ⟨prod_primes_dvd_N ((Finset.mem_powerset.mp hT).trans hS_sub), hN0⟩
  have hP_even_sub : P_even ⊆ N.divisors := by
    intro q hq
    by_cases h4 : 4 ∣ N
    · simp only [P_even, h4, ite_true] at hq
      rcases Finset.mem_image.mp hq with ⟨T, hT, rfl⟩
      have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
      have hodd : ¬ 2 ∣ ∏ p ∈ T, p := prod_primes_not_dvd_two (fun p hp => hS_pr p (hTsub hp))
      have hcop : Nat.Coprime 4 (∏ p ∈ T, p) := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using
          (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 2
      exact Nat.mem_divisors.mpr
        ⟨hcop.mul_dvd_of_dvd_of_dvd h4 (prod_primes_dvd_N (hTsub.trans hS_sub)), hN0⟩
    · simp [P_even, h4] at hq
  have hdisj : Disjoint P_odd P_even := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨T, hT, rfl⟩
    have hodd := prod_primes_not_dvd_two (fun p hp => hS_pr p (Finset.mem_powerset.mp hT hp))
    by_cases h4 : 4 ∣ N
    · simp only [P_even, h4, ite_true] at hq2
      rcases Finset.mem_image.mp hq2 with ⟨T', _, heq⟩
      exact hodd ⟨2 * ∏ p ∈ T', p, by omega⟩
    · simp [P_even, h4] at hq2
  have hzero : ∀ q ∈ N.divisors, q ∉ P_odd ∪ P_even → g q = 0 := by
    intro q hq hnot
    have hq_dvd : q ∣ N := Nat.dvd_of_mem_divisors hq
    by_cases h2 : 2 ∣ q
    · by_cases h4 : 4 ∣ q
      · by_cases h8 : 8 ∣ q
        · simp [g, Delta_of_eight_dvd h8]
        · have h4N : 4 ∣ N := h4.trans hq_dvd
          by_cases hsq : Squarefree (q / 4)
          · exfalso; apply hnot; apply Finset.mem_union_right
            simp only [P_even, h4N, ite_true, Finset.mem_image, Finset.mem_powerset]
            refine ⟨(q / 4).primeFactors, ?_, ?_⟩
            · intro p hp
              have hpr := Nat.prime_of_mem_primeFactors hp
              have hd := Nat.dvd_of_mem_primeFactors hp
              have hm2 : ¬ 2 ∣ q / 4 := by
                rcases h4 with ⟨m, rfl⟩
                rw [show 4 * m / 4 = m by omega]; exact fun ⟨k, hk⟩ => h8 ⟨k, by omega⟩
              have hpne2 : p ≠ 2 := fun heq => hm2 (heq ▸ hd)
              exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
                ⟨hpr, hd.trans ((Nat.div_dvd_of_dvd h4).trans hq_dvd), hN0⟩,
                lt_of_le_of_ne hpr.two_le (Ne.symm hpne2)⟩
            · rw [prod_primeFactors_of_sqfree hsq, Nat.mul_div_cancel' h4]
          · simp [g, Delta_of_four_dvd_not_eight h4 h8,
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      · simp [g, Delta_of_two_dvd_not_four h2 h4]
    · by_cases hsq : Squarefree q
      · exfalso; apply hnot; apply Finset.mem_union_left
        simp only [P_odd, Finset.mem_image, Finset.mem_powerset]
        refine ⟨q.primeFactors, ?_, prod_primeFactors_of_sqfree hsq⟩
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hd := Nat.dvd_of_mem_primeFactors hp
        have hpne2 : p ≠ 2 := fun heq => h2 (heq ▸ hd)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd.trans hq_dvd, hN0⟩,
          lt_of_le_of_ne hpr.two_le (Ne.symm hpne2)⟩
      · simp [g, Delta_of_not_dvd_two h2,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hsum_eq : (∑ q ∈ N.divisors, g q) = (∑ q ∈ P_odd, g q) + (∑ q ∈ P_even, g q) := by
    rw [← Finset.sum_union hdisj]
    symm
    exact Finset.sum_subset (Finset.union_subset hP_odd_sub hP_even_sub) hzero
  rw [hsum_eq]
  have hprod_expand :
      (∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)) =
        ∑ T ∈ S.powerset,
          (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ) ^ (-z)) *
            ∏ p ∈ S, if p ∈ T then B p z else A p z := by
    have hadd : (∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)) =
        ∏ p ∈ S, ((-(p : ℂ) ^ (-z) * B p z) + A p z) := by
      apply Finset.prod_congr rfl; intro p _; ring
    rw [hadd, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have h1 : (∏ p ∈ T, (-(p : ℂ) ^ (-z) * B p z)) =
        (-1 : ℂ) ^ T.card * (∏ p ∈ T, (p : ℂ) ^ (-z)) * (∏ p ∈ T, B p z) := by
      have : (∏ p ∈ T, (-(p : ℂ) ^ (-z) * B p z)) =
          ∏ p ∈ T, ((-1 : ℂ) * (p : ℂ) ^ (-z) * B p z) := by
        apply Finset.prod_congr rfl; intro p _; ring
      rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : (∏ p ∈ S, if p ∈ T then B p z else A p z) =
        (∏ p ∈ T, B p z) * (∏ p ∈ S \ T, A p z) := by
      rw [Finset.prod_ite]
      congr 1
      · congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨And.right, fun hp => ⟨hTsub hp, hp⟩⟩
      · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
    rw [h1, h2]; ring
  have hsum_odd : (∑ q ∈ P_odd, g q) = A 2 z * ∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z) := by
    rw [hprod_expand, Finset.mul_sum]; dsimp only [P_odd]; rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      have hTpr := fun p hp => (hS_pr p (hTsub hp)).1
      have hodd := prod_primes_not_dvd_two (fun p hp => hS_pr p (hTsub hp))
      dsimp only [g]
      rw [Delta_of_not_dvd_two hodd, moebius_prod_primes hTpr, cpow_prod_nat,
        ite_eq_right (fun h => absurd h hodd)]
      have hScongr : (∏ p ∈ S, if p ∣ ∏ r ∈ T, r then B p z else A p z) =
          ∏ p ∈ S, if p ∈ T then B p z else A p z := by
        apply Finset.prod_congr rfl; intro p hp
        simp only [prod_primes_dvd_iff hTpr (hS_pr p hp).1]
      rw [hScongr]; ring
    · intro T₁ hT₁ T₂ hT₂ heq; dsimp only at heq
      rw [← primeFactors_prod_primes (fun p hp => (hS_pr p (Finset.mem_powerset.mp hT₁ hp)).1),
        ← primeFactors_prod_primes (fun p hp => (hS_pr p (Finset.mem_powerset.mp hT₂ hp)).1), heq]
  have hsum_even : (∑ q ∈ P_even, g q) =
      if 4 ∣ N then (-(4 : ℂ) ^ (-z) * B 2 z) * ∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)
      else 0 := by
    by_cases h4 : 4 ∣ N
    · simp only [P_even, h4, ite_true]
      rw [hprod_expand, Finset.mul_sum, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro T hT
        have hTsub := Finset.mem_powerset.mp hT
        have hTpr := fun p hp => (hS_pr p (hTsub hp)).1
        have hodd := prod_primes_not_dvd_two (fun p hp => hS_pr p (hTsub hp))
        have h4d : 4 ∣ 4 * ∏ p ∈ T, p := dvd_mul_right 4 _
        have h8nd : ¬ 8 ∣ 4 * ∏ p ∈ T, p := fun ⟨k, hk⟩ => hodd ⟨k, by omega⟩
        have h2d : 2 ∣ 4 * ∏ p ∈ T, p := ⟨2 * ∏ p ∈ T, p, by omega⟩
        have hdiv4 : 4 * (∏ p ∈ T, p) / 4 = ∏ p ∈ T, p := by omega
        have hcpow : ((4 * ∏ p ∈ T, p : ℕ) : ℂ) ^ (-z) =
            (4 : ℂ) ^ (-z) * ∏ p ∈ T, (p : ℂ) ^ (-z) := by
          rw [nat_cpow_mul, cpow_prod_nat]; norm_num
        dsimp only [g]
        rw [Delta_of_four_dvd_not_eight h4d h8nd, hdiv4, moebius_prod_primes hTpr, hcpow]
        simp only [h2d, ite_true]
        have hScongr : (∏ p ∈ S, if p ∣ 4 * ∏ r ∈ T, r then B p z else A p z) =
            ∏ p ∈ S, if p ∈ T then B p z else A p z := by
          apply Finset.prod_congr rfl; intro p hp
          have hpr := (hS_pr p hp).1; have hgt := (hS_pr p hp).2
          have hpnd4 : ¬ p ∣ 4 := by
            intro hd; have := Nat.le_of_dvd (by norm_num) hd
            have : p = 3 ∨ p = 4 := by omega
            rcases this with rfl | rfl
            · norm_num at hd
            · exact absurd hpr (by decide)
          have hiff : p ∣ 4 * ∏ r ∈ T, r ↔ p ∈ T := by
            rw [hpr.dvd_mul, or_iff_right hpnd4, prod_primes_dvd_iff hTpr hpr]
          simp only [hiff]
        rw [hScongr]; ring
      · intro T₁ hT₁ T₂ hT₂ heq; dsimp only at heq
        have heq' : (∏ p ∈ T₁, p) = ∏ p ∈ T₂, p := by omega
        rw [← primeFactors_prod_primes (fun p hp => (hS_pr p (Finset.mem_powerset.mp hT₁ hp)).1),
          ← primeFactors_prod_primes (fun p hp => (hS_pr p (Finset.mem_powerset.mp hT₂ hp)).1), heq']
    · simp [P_even, h4]
  rw [hsum_odd, hsum_even]; split_ifs <;> ring

-- Part 3: Finite Dirichlet convolution (shiftMul and finConv)

noncomputable def shiftMul (d : ℕ) (c : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if d ∣ n then c * g (n / d) else 0

private lemma shiftMul_zero {d : ℕ} {c : ℝ} {g : ℕ → ℝ} (hg0 : g 0 = 0) :
    shiftMul d c g 0 = 0 := by
  unfold shiftMul
  split_ifs <;> simp [hg0]

private lemma summable_abs_shiftMul {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {g : ℕ → ℝ}
    (hg : Summable (fun n => |g n|)) :
    Summable (fun n => |shiftMul d c g n|) ∧
      (∑' n : ℕ, |shiftMul d c g n|) = |c| * (∑' m : ℕ, |g m|) := by
  have hd0 : 0 < d := by omega
  have hinj : Function.Injective (fun m : ℕ => d * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hd0 h
  have hcomp : (fun m : ℕ => |shiftMul d c g (d * m)|) = fun m : ℕ => |c| * |g m| := by
    funext m
    unfold shiftMul
    simp only [dvd_mul_right, ite_true]
    rw [Nat.mul_div_cancel_left m hd0, abs_mul]
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => d * m) → |shiftMul d c g n| = 0 := by
    intro n hn
    have hnd : ¬ d ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    unfold shiftMul
    simp [hnd]
  have hsupp' : Function.support (fun n : ℕ => |shiftMul d c g n|) ⊆
      Set.range (fun m : ℕ => d * m) :=
    fun n hn => by_contra fun hnot => hn (hsupp n hnot)
  have hsum_m : Summable (fun m : ℕ => |shiftMul d c g (d * m)|) := by
    rw [hcomp]; exact hg.mul_left |c|
  have hsum_n : Summable (fun n : ℕ => |shiftMul d c g n|) :=
    (Function.Injective.summable_iff hinj hsupp).mp hsum_m
  refine ⟨hsum_n, ?_⟩
  rw [← hinj.tsum_eq hsupp', hcomp, tsum_mul_left]

private lemma tsum_shiftMul_dirichlet {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {g : ℕ → ℝ}
    (z : ℂ) :
    (∑' n : ℕ, (shiftMul d c g n : ℂ) * (n : ℂ) ^ (-z)) =
      ((c : ℂ) * (d : ℂ) ^ (-z)) * (∑' m : ℕ, (g m : ℂ) * (m : ℂ) ^ (-z)) := by
  have hd0 : 0 < d := by omega
  have hinj : Function.Injective (fun m : ℕ => d * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hd0 h
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => d * m) →
      (shiftMul d c g n : ℂ) * (n : ℂ) ^ (-z) = 0 := by
    intro n hn
    have hnd : ¬ d ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    unfold shiftMul
    simp [hnd]
  have hsupp' : Function.support (fun n : ℕ => (shiftMul d c g n : ℂ) * (n : ℂ) ^ (-z)) ⊆
      Set.range (fun m : ℕ => d * m) :=
    fun n hn => by_contra fun hnot => hn (hsupp n hnot)
  have hcomp : (fun m : ℕ => (shiftMul d c g (d * m) : ℂ) * ((d * m : ℕ) : ℂ) ^ (-z)) =
      fun m : ℕ => ((c : ℂ) * (d : ℂ) ^ (-z)) * ((g m : ℂ) * (m : ℂ) ^ (-z)) := by
    funext m
    unfold shiftMul
    simp only [dvd_mul_right, ite_true]
    rw [Nat.mul_div_cancel_left m hd0, nat_cpow_mul]
    push_cast; ring
  rw [← hinj.tsum_eq hsupp', hcomp, tsum_mul_left]

noncomputable def finConv (F : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ F, shiftMul d (f d) g n

private lemma finConv_zero {F : Finset ℕ} {f g : ℕ → ℝ} (hg0 : g 0 = 0) :
    finConv F f g 0 = 0 := by
  unfold finConv
  exact Finset.sum_eq_zero fun d _ => shiftMul_zero hg0

private lemma summable_abs_finConv {F : Finset ℕ} (hF : ∀ d ∈ F, 1 ≤ d)
    (f : ℕ → ℝ) {g : ℕ → ℝ} (hg : Summable (fun n => |g n|)) :
    Summable (fun n => |finConv F f g n|) ∧
      (∑' n : ℕ, |finConv F f g n|) ≤ (∑ d ∈ F, |f d|) * (∑' m : ℕ, |g m|) := by
  have hdom_sum : Summable (fun n : ℕ => ∑ d ∈ F, |shiftMul d (f d) g n|) :=
    summable_sum fun d hd => (summable_abs_shiftMul (hF d hd) (f d) hg).1
  have hsum : Summable (fun n : ℕ => |finConv F f g n|) := by
    refine hdom_sum.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    unfold finConv
    exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℕ, |finConv F f g n|)
      ≤ ∑' n : ℕ, ∑ d ∈ F, |shiftMul d (f d) g n| :=
        hsum.tsum_le_tsum (fun n => Finset.abs_sum_le_sum_abs _ _) hdom_sum
    _ = ∑ d ∈ F, ∑' n : ℕ, |shiftMul d (f d) g n| :=
        Summable.tsum_finsetSum fun d hd => (summable_abs_shiftMul (hF d hd) (f d) hg).1
    _ = ∑ d ∈ F, |f d| * (∑' m : ℕ, |g m|) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact (summable_abs_shiftMul (hF d hd) (f d) hg).2
    _ = (∑ d ∈ F, |f d|) * (∑' m : ℕ, |g m|) := (Finset.sum_mul _ _ _).symm

private lemma summable_dirichlet_of_abs {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hg : Summable (fun n => |g n|)) {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun n : ℕ => (g n : ℂ) * (n : ℂ) ^ (-z)) := by
  refine Summable.of_norm_bounded (g := fun n => |g n|) hg (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [hg0]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_cpow_neg_le (by omega) hz)

private lemma tsum_finConv_dirichlet {F : Finset ℕ} (hF : ∀ d ∈ F, 1 ≤ d)
    (f : ℕ → ℝ) {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg : Summable (fun n => |g n|))
    {z : ℂ} (hz : 0 ≤ z.re) :
    (∑' n : ℕ, (finConv F f g n : ℂ) * (n : ℂ) ^ (-z)) =
      (∑ d ∈ F, (f d : ℂ) * (d : ℂ) ^ (-z)) * (∑' m : ℕ, (g m : ℂ) * (m : ℂ) ^ (-z)) := by
  have heq : (fun n : ℕ => (finConv F f g n : ℂ) * (n : ℂ) ^ (-z)) =
      fun n : ℕ => ∑ d ∈ F, (shiftMul d (f d) g n : ℂ) * (n : ℂ) ^ (-z) := by
    funext n
    unfold finConv
    rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [heq]
  have hs : ∀ d ∈ F, Summable (fun n : ℕ => (shiftMul d (f d) g n : ℂ) * (n : ℂ) ^ (-z)) := by
    intro d hd
    exact summable_dirichlet_of_abs (shiftMul_zero hg0)
      (summable_abs_shiftMul (hF d hd) (f d) hg).1 hz
  rw [Summable.tsum_finsetSum hs]
  calc
    (∑ d ∈ F, ∑' n : ℕ, (shiftMul d (f d) g n : ℂ) * (n : ℂ) ^ (-z))
      = ∑ d ∈ F, ((f d : ℂ) * (d : ℂ) ^ (-z)) * (∑' m : ℕ, (g m : ℂ) * (m : ℂ) ^ (-z)) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact tsum_shiftMul_dirichlet (hF d hd) (f d) z
    _ = (∑ d ∈ F, (f d : ℂ) * (d : ℂ) ^ (-z)) * (∑' m : ℕ, (g m : ℂ) * (m : ℂ) ^ (-z)) :=
        (Finset.sum_mul _ _ _).symm

-- Part 4: Odd-prime tail Dirichlet coefficients

noncomputable def alphaP (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2

noncomputable def oddAlphaConst (s : Finset ℕ) : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1

noncomputable def dLoc (s : Finset ℕ) (p k : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ p ∉ s then
    if k = 0 then 1
    else if k = 1 then (2 / ((p : ℝ) - 1) ^ 2) / alphaP p
    else if k = 2 then (-1 / ((p : ℝ) - 1) ^ 2) / alphaP p
    else 0
  else if k = 0 then 1 else 0

noncomputable def tailRaw (s : Finset ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, dLoc s p (n.factorization p)

noncomputable def tailCoeff (s : Finset ℕ) (n : ℕ) : ℝ :=
  oddAlphaConst s * tailRaw s n

private lemma alphaP_bounds {p : ℕ} (hp : 2 < p) :
    (3 / 4 : ℝ) ≤ alphaP p ∧ alphaP p ≤ 1 := by
  unfold alphaP
  have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  have h2 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma multipliable_alpha (P : ℕ → Prop) [DecidablePred P] :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ P p then alphaP p else 1) := by
  have hs : Summable (fun p : ℕ => (4 : ℝ) / (p : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4
  have hn : Summable (fun p : ℕ => ‖(if Nat.Prime p ∧ 2 < p ∧ P p then alphaP p else 1) - 1‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    split_ifs with h
    · unfold alphaP
      have hsub : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 - 1 = -(1 / ((p : ℝ) - 1) ^ 2) := by ring
      rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hden1 : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hden2 : 0 < (p : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    · simp only [sub_self, norm_zero]; positivity
  have hm := multipliable_one_add_of_summable hn
  simpa only [add_sub_cancel] using hm

private lemma oddAlphaConst_bounds (s : Finset ℕ) :
    0 ≤ oddAlphaConst s ∧ oddAlphaConst s ≤ 1 := by
  have hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) := by
    convert multipliable_alpha (fun p => p ∉ s) using 1
  constructor
  · apply ge_of_tendsto hm.hasProd
    refine Filter.Eventually.of_forall fun F => ?_
    apply Finset.prod_nonneg
    intro p _
    split_ifs with h
    · linarith [(alphaP_bounds h.2.1).1]
    · norm_num
  · apply le_of_tendsto hm.hasProd
    refine Filter.Eventually.of_forall fun F => ?_
    have hle : (∏ p ∈ F, if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) ≤
        ∏ p ∈ F, (1 : ℝ) := by
      apply prod_le_prod_real
      · intro p _
        split_ifs with h
        · linarith [(alphaP_bounds h.2.1).1]
        · norm_num
      · intro p _
        split_ifs with h
        · exact (alphaP_bounds h.2.1).2
        · exact le_rfl
    simpa using hle

private lemma oddAlphaConst_split (s P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p ∉ s) :
    oddAlphaConst s = (∏ p ∈ P, alphaP p) * oddAlphaConst (s ∪ P) := by
  have hf : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) := by
    convert multipliable_alpha (fun p => p ∉ s) using 1
  have hfun : (fun p : ℕ => if p ∈ P then 1 else if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) =
      fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s ∪ P then alphaP p else 1 := by
    funext p
    by_cases hpP : p ∈ P
    · simp [hpP]
    · simp [hpP]
  have hg : Multipliable (fun p : ℕ =>
      if p ∈ P then 1 else if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) := by
    rw [hfun]
    convert multipliable_alpha (fun p => p ∉ s ∪ P) using 1
  unfold oddAlphaConst
  rw [tprod_split_finset P hf hg, hfun]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  simp [hP p hp]

private lemma oddAlphaConst_pos (s : Finset ℕ) : 0 < oddAlphaConst s := by
  -- Use oddAlphaConst_split on primes <= 3 and elementary lower bound via exp(-2/k^2) or simpler:
  -- Actually for every finite set F of odd primes, prod >= prod_{k=1}^M (1 - 1/(4*k^2)) >= 1/2!
  -- Wait: 1 - 1/(4*k^2) = (2k-1)(2k+1)/(2k)^2 > (2k-1)/(2k+1) ?? No, even simpler:
  -- For k >= 1: 1 - 1/(4k^2) >= (2k-1)/(2k)?? No, check telescoping:
  -- prod_{k=1}^M (1 - 1/(4*k^2)) >= 1/2 + 1/(4*M + 2) >= 1/2!
  -- Proof by induction on M: (1/2 + 1/(4M+2)) * (1 - 1/(4(M+1)^2)) >= 1/2 + 1/(4(M+1)+2)!
  -- Even simpler: (2M + 2)/(4M + 2) = (M + 1)/(2M + 1)!
  -- Check: ((M+1)/(2M+1)) * (1 - 1/(4(M+1)^2)) = (M+1)/(2M+1) * (4M^2+8M+3)/(4(M+1)^2)
  -- = (2M+1)(2M+3) / (4(2M+1)(M+1)) = (2M+3)/(4M+4) >= (M+2)/(2M+3)??
  -- Wait: (2M+3)^2 = 4M^2+12M+9 > 4M^2+12M+8 = 4(M+1)(M+2)!! YES!!
  have htel : ∀ M : ℕ, 1 ≤ M →
      ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) ≤ ∏ k ∈ Finset.Icc 1 M, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp; norm_num
    | succ m hm ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hfac_nn : 0 ≤ 1 - 1 / (4 * (((m + 1 : ℕ) : ℝ)) ^ 2) := by
        have : (4 : ℝ) ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
        have := one_div_le_one_div_of_le (by norm_num) this
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hfac_nn)
      push_cast
      have hd1 : 0 < 2 * ((m : ℝ) + 1) + 1 := by linarith
      have hd2 : 0 < 2 * (m : ℝ) + 1 := by linarith
      have hd3 : 0 < 4 * ((m : ℝ) + 1) ^ 2 := by positivity
      rw [one_sub_div hd3.ne', div_mul_div_comm, div_le_div_iff₀ hd1 (mul_pos hd3 hd2)]
      nlinarith
  have hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) := by
    convert multipliable_alpha (fun p => p ∉ s) using 1
  have hge_half : (1 / 2 : ℝ) ≤ oddAlphaConst s := by
    apply ge_of_tendsto hm.hasProd
    refine Filter.Eventually.of_forall fun F => ?_
    set G : Finset ℕ := F.filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∉ s)
    have h1 : (∏ p ∈ F, if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) =
        ∏ p ∈ G, alphaP p := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    set K : Finset ℕ := G.image (fun p : ℕ => (p - 1) / 2)
    have h2 : (∏ p ∈ G, alphaP p) = ∏ k ∈ K, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      symm
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro p hp
        have hpm := (Finset.mem_filter.mp hp).2
        rcases hpm.1.odd_of_ne_two (by omega) with ⟨k, rfl⟩
        have hk : (2 * k + 1 - 1) / 2 = k := by omega
        rw [hk]; unfold alphaP
        have hk1 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        push_cast; field_simp [hk1]; ring
      · intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        rcases h1.1.odd_of_ne_two (by omega) with ⟨k₁, rfl⟩
        rcases h2.1.odd_of_ne_two (by omega) with ⟨k₂, rfl⟩
        omega
    set M := K.sup id + 1
    have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hsub : K ⊆ Finset.Icc 1 M := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      have hpm := (Finset.mem_filter.mp hp).2
      have hge1 : 1 ≤ (p - 1) / 2 := by omega
      have hleM : (p - 1) / 2 ≤ M := by
        have := Finset.le_sup (f := id) hk; dsimp at this; omega
      exact Finset.mem_Icc.mpr ⟨hge1, hleM⟩
    have h3 : (∏ k ∈ Finset.Icc 1 M, (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤
        ∏ k ∈ K, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      rw [← Finset.prod_sdiff hsub]
      have hK_nn : 0 ≤ ∏ k ∈ K, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        apply Finset.prod_nonneg
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1
        have : (4 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hsd_le1 : (∏ k ∈ Finset.Icc 1 M \ K, (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤ 1 := by
        calc
          (∏ k ∈ Finset.Icc 1 M \ K, (1 - 1 / (4 * (k : ℝ) ^ 2)))
            ≤ ∏ k ∈ Finset.Icc 1 M \ K, (1 : ℝ) := by
              apply prod_le_prod_real
              · intro k hk
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
                have : (4 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
                have := one_div_le_one_div_of_le (by norm_num) this
                linarith
              · intro k _
                have hpos : (0 : ℝ) ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
                linarith
          _ = 1 := Finset.prod_const_one
      exact mul_le_of_le_one_left hK_nn hsd_le1
    have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [h1, h2]
    exact hhalf.trans ((htel M hM).trans h3)
  linarith

private lemma tailRaw_mul_of_coprime (s : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    tailRaw s (a * b) = tailRaw s a * tailRaw s b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  unfold tailRaw
  simp only [ha, hb, hab, ite_false]
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnd : ¬ p ∣ b := fun hd =>
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnd : ¬ p ∣ a := fun hd =>
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
      zero_add]

private lemma tailRaw_prime_pow (s : Finset ℕ) {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    tailRaw s (p ^ k) = dLoc s p k := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold tailRaw
  simp only [hne, ite_false]
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

private lemma divisors_prime_sq (p : ℕ) (hp : Nat.Prime p) :
    (p ^ 2).divisors = {1, p, p ^ 2} := by
  rw [Nat.divisors_prime_pow hp]
  ext d
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, by simp⟩

private lemma sum_divisors_mul_coprime {M : Type*} [AddCommMonoid M]
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (f : ℕ → M) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
      (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha hb⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
    have hc12 : Nat.Coprime p₁.1 p₂.2 :=
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors h2b)
    have hc21 : Nat.Coprime p₂.1 p₁.2 :=
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors h1b)
    have hd1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
    have hd2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hpos : 0 < p₁.1 := Nat.pos_of_mem_divisors h1a
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (hfst ▸ heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    have hddvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, ?_⟩
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hddvd]

private lemma tailRaw_sum_divisors_abs (s P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p ∉ s) :
    (∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailRaw s n|) =
      ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) / alphaP p := by
  induction P using Finset.induction_on with
  | empty =>
    simp [tailRaw]
  | insert a Q ha ih =>
    have ha_m := hP a (Finset.mem_insert_self a Q)
    have hQ_m : ∀ p ∈ Q, Nat.Prime p ∧ 2 < p ∧ p ∉ s := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hD0 : (∏ p ∈ Q, p ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero 2 (hQ_m p hp).1.ne_zero
    have ha20 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_m.1.ne_zero
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ Q, p ^ 2) := by
      have hcop1 : Nat.Coprime a (∏ p ∈ Q, p ^ 2) := by
        refine ha_m.1.coprime_iff_not_dvd.mpr ?_
        have hsq_eq : (∏ p ∈ Q, p ^ 2) = (∏ p ∈ Q, p) ^ 2 := Finset.prod_pow Q 2 id
        rw [hsq_eq, sq, ha_m.1.dvd_mul, or_self,
          prod_primes_dvd_iff (fun p hp => (hQ_m p hp).1) ha_m.1]
        exact ha
      exact hcop1.pow_left 2
    rw [sum_divisors_mul_coprime ha20 hD0 hcop]
    have hsplit : (∑ d₁ ∈ (a ^ 2).divisors, ∑ d₂ ∈ (∏ p ∈ Q, p ^ 2).divisors, |tailRaw s (d₁ * d₂)|) =
        (∑ d₁ ∈ (a ^ 2).divisors, |tailRaw s d₁|) *
          (∑ d₂ ∈ (∏ p ∈ Q, p ^ 2).divisors, |tailRaw s d₂|) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      have hd₁0 : d₁ ≠ 0 := (Nat.pos_of_mem_divisors hd₁).ne'
      have hd₂0 : d₂ ≠ 0 := (Nat.pos_of_mem_divisors hd₂).ne'
      have hcop_d : Nat.Coprime d₁ d₂ :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁) |>.coprime_dvd_right
          (Nat.dvd_of_mem_divisors hd₂)
      rw [tailRaw_mul_of_coprime s hd₁0 hd₂0 hcop_d, abs_mul]
    rw [hsplit, ih hQ_m]
    congr 1
    rw [divisors_prime_sq a ha_m.1]
    have h1a : (1 : ℕ) ∉ ({a, a ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have : 2 < a := ha_m.2.1
      have : 1 < a ^ 2 := by nlinarith
      omega
    have haa2 : a ∉ ({a ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      have : 2 < a := ha_m.2.1
      nlinarith
    rw [Finset.sum_insert h1a, Finset.sum_insert haa2, Finset.sum_singleton]
    have ht1 : tailRaw s 1 = 1 := by simp [tailRaw]
    have hta : tailRaw s a = dLoc s a 1 := by
      simpa using tailRaw_prime_pow s ha_m.1 (k := 1) le_rfl
    have hta2 : tailRaw s (a ^ 2) = dLoc s a 2 :=
      tailRaw_prime_pow s ha_m.1 (k := 2) (by omega)
    rw [ht1, hta, hta2]
    unfold dLoc
    simp only [ha_m.1, ha_m.2.1, ha_m.2.2, and_self, not_false_eq_true, ite_true,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ite_false]
    have halpha : 0 < alphaP a := by linarith [(alphaP_bounds ha_m.2.1).1]
    have hden : 0 < ((a : ℝ) - 1) ^ 2 := by
      have : (2 : ℝ) < (a : ℝ) := by exact_mod_cast ha_m.2.1
      nlinarith
    rw [abs_one, abs_of_nonneg (by positivity), abs_div, abs_of_pos halpha,
      show |-1 / ((a : ℝ) - 1) ^ 2| = 1 / ((a : ℝ) - 1) ^ 2 by
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]]
    have h1 : (1 : ℝ) + (2 / ((a : ℝ) - 1) ^ 2 / alphaP a + 1 / ((a : ℝ) - 1) ^ 2 / alphaP a) =
        (alphaP a + 3 / ((a : ℝ) - 1) ^ 2) / alphaP a := by
      field_simp [halpha.ne']; ring
    rw [h1]
    congr 1
    unfold alphaP
    ring

private lemma tailRaw_sum_divisors_dirichlet (s P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p ∉ s) (z : ℂ) :
    (∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, (tailRaw s n : ℂ) * (n : ℂ) ^ (-z)) =
      ∏ p ∈ P, A p z / (alphaP p : ℂ) := by
  induction P using Finset.induction_on with
  | empty =>
    simp [tailRaw]
  | insert a Q ha ih =>
    have ha_m := hP a (Finset.mem_insert_self a Q)
    have hQ_m : ∀ p ∈ Q, Nat.Prime p ∧ 2 < p ∧ p ∉ s := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hD0 : (∏ p ∈ Q, p ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero 2 (hQ_m p hp).1.ne_zero
    have ha20 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_m.1.ne_zero
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ Q, p ^ 2) := by
      have hcop1 : Nat.Coprime a (∏ p ∈ Q, p ^ 2) := by
        refine ha_m.1.coprime_iff_not_dvd.mpr ?_
        have hsq_eq : (∏ p ∈ Q, p ^ 2) = (∏ p ∈ Q, p) ^ 2 := Finset.prod_pow Q 2 id
        rw [hsq_eq, sq, ha_m.1.dvd_mul, or_self,
          prod_primes_dvd_iff (fun p hp => (hQ_m p hp).1) ha_m.1]
        exact ha
      exact hcop1.pow_left 2
    rw [sum_divisors_mul_coprime ha20 hD0 hcop]
    have hsplit : (∑ d₁ ∈ (a ^ 2).divisors, ∑ d₂ ∈ (∏ p ∈ Q, p ^ 2).divisors,
          (tailRaw s (d₁ * d₂) : ℂ) * ((d₁ * d₂ : ℕ) : ℂ) ^ (-z)) =
        (∑ d₁ ∈ (a ^ 2).divisors, (tailRaw s d₁ : ℂ) * (d₁ : ℂ) ^ (-z)) *
          (∑ d₂ ∈ (∏ p ∈ Q, p ^ 2).divisors, (tailRaw s d₂ : ℂ) * (d₂ : ℂ) ^ (-z)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      have hd₁0 : d₁ ≠ 0 := (Nat.pos_of_mem_divisors hd₁).ne'
      have hd₂0 : d₂ ≠ 0 := (Nat.pos_of_mem_divisors hd₂).ne'
      have hcop_d : Nat.Coprime d₁ d₂ :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁) |>.coprime_dvd_right
          (Nat.dvd_of_mem_divisors hd₂)
      rw [tailRaw_mul_of_coprime s hd₁0 hd₂0 hcop_d, nat_cpow_mul]
      push_cast; ring
    rw [hsplit, ih hQ_m]
    congr 1
    rw [divisors_prime_sq a ha_m.1]
    have h1a : (1 : ℕ) ∉ ({a, a ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have h2a : 2 < a := ha_m.2.1
      have h1a2 : 1 < a ^ 2 := by nlinarith
      omega
    have haa2 : a ∉ ({a ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      have h2a : 2 < a := ha_m.2.1
      nlinarith
    rw [Finset.sum_insert h1a, Finset.sum_insert haa2, Finset.sum_singleton]
    have ht1 : tailRaw s 1 = 1 := by simp [tailRaw]
    have hta : tailRaw s a = dLoc s a 1 := by
      simpa using tailRaw_prime_pow s ha_m.1 (k := 1) le_rfl
    have hta2 : tailRaw s (a ^ 2) = dLoc s a 2 :=
      tailRaw_prime_pow s ha_m.1 (k := 2) (by omega)
    rw [ht1, hta, hta2]
    unfold dLoc
    simp only [ha_m.1, ha_m.2.1, ha_m.2.2, and_self, not_false_eq_true, ite_true,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ite_false]
    rw [A_poly_expansion ha_m.1.two_le z]
    have halpha : (alphaP a : ℂ) ≠ 0 := by
      have : 0 < alphaP a := by linarith [(alphaP_bounds ha_m.2.1).1]
      exact_mod_cast this.ne'
    have h1c : ((1 : ℕ) : ℂ) ^ (-z) = 1 := by simp
    rw [h1c]
    have halpha' : (alphaP a : ℂ) ≠ 0 := halpha
    have h1 : (1 : ℂ) * 1 +
        ((2 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * (a : ℂ) ^ (-z) +
        ((-1 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * ((a ^ 2 : ℕ) : ℂ) ^ (-z) =
        ((alphaP a : ℂ) +
          ((2 / ((a : ℝ) - 1) ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (-z) +
          ((-1 / ((a : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((a ^ 2 : ℕ) : ℂ) ^ (-z)) / (alphaP a : ℂ) := by
      push_cast
      field_simp [halpha']
    calc
      (1 : ℂ) * 1 +
          (((2 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * (a : ℂ) ^ (-z) +
            ((-1 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * ((a ^ 2 : ℕ) : ℂ) ^ (-z))
        = (1 : ℂ) * 1 +
            ((2 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * (a : ℂ) ^ (-z) +
            ((-1 / ((a : ℝ) - 1) ^ 2 / alphaP a : ℝ) : ℂ) * ((a ^ 2 : ℕ) : ℂ) ^ (-z) := by ring
      _ = ((alphaP a : ℂ) +
            ((2 / ((a : ℝ) - 1) ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (-z) +
            ((-1 / ((a : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((a ^ 2 : ℕ) : ℂ) ^ (-z)) / (alphaP a : ℂ) := h1
      _ = _ := by
          unfold alphaP
          rfl

-- Wallis product upper bound for prod_{p odd} (1 + 2/(p-1)^2) <= 4 <= 6
private lemma wallis_telescope (M : ℕ) (hM : 1 ≤ M) :
    (∏ k ∈ Finset.Icc 2 M, (k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) + 1))) =
      2 * (M : ℝ) / ((M : ℝ) + 1) := by
  induction M, hM using Nat.le_induction with
  | base => simp; norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hm0, hm1, hm2]; ring

private lemma prod_one_add_inv_sq_le (M : ℕ) (hM : 1 ≤ M) :
    (∏ k ∈ Finset.Icc 1 M, (1 + 1 / (k : ℝ) ^ 2)) ≤ 4 := by
  have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  have h1 : (1 : ℝ) + 1 / ((1 : ℕ) : ℝ) ^ 2 = 2 := by norm_num
  rw [h1]
  have hle : (∏ k ∈ Finset.Icc 2 M, (1 + 1 / (k : ℝ) ^ 2)) ≤
      ∏ k ∈ Finset.Icc 2 M, (k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) + 1)) := by
    apply prod_le_prod_real (fun _ _ => by positivity)
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden1 : 0 < (k : ℝ) ^ 2 := by positivity
    have hden2 : 0 < ((k : ℝ) - 1) * ((k : ℝ) + 1) := by nlinarith
    rw [one_add_div hden1.ne', div_le_div_iff₀ hden1 hden2]; nlinarith
  have h2 : 2 * (M : ℝ) / ((M : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]; linarith
  linarith [hle.trans_eq (wallis_telescope M hM)]

private lemma prod_odd_one_add_two_div_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) :
    (∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2)) ≤ 6 := by
  have hle1 : (∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2)) ≤
      ∏ p ∈ P, (1 + 4 / ((p : ℝ) - 1) ^ 2) := by
    apply prod_le_prod_real (fun _ _ => by positivity)
    intro p hp
    have hdiv : 2 / ((p : ℝ) - 1) ^ 2 ≤ 4 / ((p : ℝ) - 1) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  set K : Finset ℕ := P.image (fun p : ℕ => (p - 1) / 2)
  have hK : (∏ p ∈ P, (1 + 4 / ((p : ℝ) - 1) ^ 2)) = ∏ k ∈ K, (1 + 1 / (k : ℝ) ^ 2) := by
    symm; rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      rcases (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega) with ⟨k, rfl⟩
      have hk : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk]
      have hk1 : (k : ℝ) ≠ 0 := by have := (hP (2 * k + 1) hp).2; exact_mod_cast (show k ≠ 0 by omega)
      push_cast; field_simp [hk1]; ring
    · intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
      rcases (hP p₁ hp₁).1.odd_of_ne_two (by have := (hP p₁ hp₁).2; omega) with ⟨k₁, rfl⟩
      rcases (hP p₂ hp₂).1.odd_of_ne_two (by have := (hP p₂ hp₂).2; omega) with ⟨k₂, rfl⟩
      omega
  set M := K.sup id + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hsub : K ⊆ Finset.Icc 1 M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have := (hP p hp).2
    have hleM : (p - 1) / 2 ≤ M := by have := Finset.le_sup (f := id) hk; dsimp at this; omega
    exact Finset.mem_Icc.mpr ⟨by omega, hleM⟩
  have h4 : (∏ k ∈ K, (1 + 1 / (k : ℝ) ^ 2)) ≤ 4 := by
    refine (prod_le_prod_subset_one_le hsub ?_).trans (prod_one_add_inv_sq_le M hM)
    intro k _
    have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  linarith [hle1.trans_eq hK]

private lemma mem_divisors_of_tailCoeff_ne_zero {s : Finset ℕ} {n M : ℕ}
    (hM : n < M) (hne : tailCoeff s n ≠ 0) :
    n ∈ (∏ p ∈ (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∉ s), p ^ 2).divisors := by
  set P := (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∉ s)
  have hraw : tailRaw s n ≠ 0 := by
    intro h; apply hne; unfold tailCoeff; rw [h, mul_zero]
  have hn0 : n ≠ 0 := by
    intro h; apply hraw; unfold tailRaw; simp [h]
  have hD0 : (∏ p ∈ P, p ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact pow_ne_zero 2 (Finset.mem_filter.mp hp).2.1.ne_zero
  rw [Nat.mem_divisors]
  refine ⟨?_, hD0⟩
  rw [← Nat.factorization_le_iff_dvd hn0 hD0]
  intro p
  by_cases hpf : p ∈ n.primeFactors
  · have hd : dLoc s p (n.factorization p) ≠ 0 := by
      intro hz; apply hraw; unfold tailRaw; rw [ite_eq_right (fun h => absurd h hn0)]
      exact Finset.prod_eq_zero hpf hz
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hn0
      (Nat.dvd_of_mem_primeFactors hpf)
    have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hpf)
    have hcond : Nat.Prime p ∧ 2 < p ∧ p ∉ s := by
      by_contra hnc
      apply hd; unfold dLoc; simp [hnc, show n.factorization p ≠ 0 by omega]
    have hle2 : n.factorization p ≤ 2 := by
      by_contra hgt; push Not at hgt
      apply hd; unfold dLoc
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, not_false_eq_true, ite_true,
        show n.factorization p ≠ 0 by omega, show n.factorization p ≠ 1 by omega,
        show n.factorization p ≠ 2 by omega, ite_false]
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcond⟩
    have hp2dvd : p ^ 2 ∣ ∏ q ∈ P, q ^ 2 := Finset.dvd_prod_of_mem (fun q => q ^ 2) hpP
    have h2le : 2 ≤ (∏ q ∈ P, q ^ 2).factorization p :=
      (hpr.pow_dvd_iff_le_factorization hD0).mp hp2dvd
    exact hle2.trans h2le
  · have hzero : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hzero]; exact Nat.zero_le _

private lemma summable_abs_tailCoeff (s : Finset ℕ) :
    Summable (fun n : ℕ => |tailCoeff s n|) ∧ (∑' n : ℕ, |tailCoeff s n|) ≤ 6 := by
  have hfin : ∀ F : Finset ℕ, (∑ n ∈ F, |tailCoeff s n|) ≤ 6 := by
    intro F
    set M := F.sup id + 1
    set P := (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∉ s)
    have hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p ∉ s := fun p hp => (Finset.mem_filter.mp hp).2
    have hle1 : (∑ n ∈ F, |tailCoeff s n|) ≤ ∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailCoeff s n| := by
      have hsub : F.filter (fun n => tailCoeff s n ≠ 0) ⊆ (∏ p ∈ P, p ^ 2).divisors := by
        intro n hn
        have hnF := (Finset.mem_filter.mp hn).1
        have hne := (Finset.mem_filter.mp hn).2
        have hlt : n < M := by have := Finset.le_sup (f := id) hnF; dsimp at this; omega
        exact mem_divisors_of_tailCoeff_ne_zero hlt hne
      calc
        (∑ n ∈ F, |tailCoeff s n|)
          = ∑ n ∈ F.filter (fun n => tailCoeff s n ≠ 0), |tailCoeff s n| := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro n hn hnot
            simp only [Finset.mem_filter, hn, true_and, not_not] at hnot
            simp [hnot]
        _ ≤ ∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailCoeff s n| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hval : (∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailCoeff s n|) =
        oddAlphaConst (s ∪ P) * ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) := by
      have hCnn : 0 ≤ oddAlphaConst s := (oddAlphaConst_bounds s).1
      calc
        (∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailCoeff s n|)
          = oddAlphaConst s * ∑ n ∈ (∏ p ∈ P, p ^ 2).divisors, |tailRaw s n| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            unfold tailCoeff; rw [abs_mul, abs_of_nonneg hCnn]
        _ = ((∏ p ∈ P, alphaP p) * oddAlphaConst (s ∪ P)) *
              ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) / alphaP p := by
            rw [oddAlphaConst_split s P hP, tailRaw_sum_divisors_abs s P hP]
        _ = oddAlphaConst (s ∪ P) *
              ∏ p ∈ P, alphaP p * ((1 + 2 / ((p : ℝ) - 1) ^ 2) / alphaP p) := by
            rw [Finset.prod_mul_distrib]; ring
        _ = oddAlphaConst (s ∪ P) * ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) := by
            congr 1; apply Finset.prod_congr rfl
            intro p hp
            have ha0 : alphaP p ≠ 0 := by linarith [(alphaP_bounds (hP p hp).2.1).1]
            exact mul_div_cancel₀ _ ha0
    have h6 : oddAlphaConst (s ∪ P) * ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) ≤ 6 := by
      have hprod_nn : 0 ≤ ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) :=
        Finset.prod_nonneg fun _ _ => by positivity
      calc
        oddAlphaConst (s ∪ P) * ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2)
          ≤ 1 * ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (oddAlphaConst_bounds _).2 hprod_nn
        _ = ∏ p ∈ P, (1 + 2 / ((p : ℝ) - 1) ^ 2) := one_mul _
        _ ≤ 6 := prod_odd_one_add_two_div_sq_le P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    exact hle1.trans (hval.trans_le h6)
  have hsum : Summable (fun n : ℕ => |tailCoeff s n|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma tailCoeff_zero (s : Finset ℕ) : tailCoeff s 0 = 0 := by
  simp [tailCoeff, tailRaw]

private lemma tsum_tailCoeff_dirichlet (s : Finset ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    (∑' n : ℕ, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z)) = oddTail s z := by
  let P : ℕ → Finset ℕ := fun M => (Finset.range M).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∉ s)
  let D : ℕ → Finset ℕ := fun M => (∏ p ∈ P M, p ^ 2).divisors
  have hsum_dir : Summable (fun n : ℕ => (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z)) :=
    summable_dirichlet_of_abs (tailCoeff_zero s) (summable_abs_tailCoeff s).1 hz
  -- 1. Partial sums over D M converge to the tsum
  have hLHS : Tendsto (fun M : ℕ => ∑ n ∈ D M, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z))
      atTop (nhds (∑' n : ℕ, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := Metric.tendsto_atTop.mp hsum_dir.hasSum ε hε
    rcases hhs with ⟨F₀, hF₀⟩
    refine ⟨F₀.sup id + 1, fun M hM => ?_⟩
    have heq_sub : (∑ n ∈ D M, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z)) =
        ∑ n ∈ D M ∪ F₀, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro n hn hnot
      by_cases hne : tailCoeff s n = 0
      · simp [hne]
      · exfalso
        have hnF₀ : n ∈ F₀ := by
          rcases Finset.mem_union.mp hn with h1 | h2
          · exact absurd h1 hnot
          · exact h2
        have hlt : n < M := by have := Finset.le_sup (f := id) hnF₀; dsimp at this; omega
        exact hnot (mem_divisors_of_tailCoeff_ne_zero hlt hne)
    rw [heq_sub]
    exact hF₀ (D M ∪ F₀) Finset.subset_union_right
  -- 2. Partial sums over D M equal oddAlphaConst (s ∪ P M) * prod_{p ∈ P M} A p z
  have hformula : ∀ M : ℕ,
      (∑ n ∈ D M, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z)) =
        (oddAlphaConst (s ∪ P M) : ℂ) * ∏ p ∈ P M, A p z := by
    intro M
    have hPM : ∀ p ∈ P M, Nat.Prime p ∧ 2 < p ∧ p ∉ s := fun p hp => (Finset.mem_filter.mp hp).2
    calc
      (∑ n ∈ D M, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z))
        = (oddAlphaConst s : ℂ) * ∑ n ∈ D M, (tailRaw s n : ℂ) * (n : ℂ) ^ (-z) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; unfold tailCoeff; push_cast; ring
      _ = ((∏ p ∈ P M, (alphaP p : ℂ)) * (oddAlphaConst (s ∪ P M) : ℂ)) *
            ∏ p ∈ P M, A p z / (alphaP p : ℂ) := by
          rw [oddAlphaConst_split s (P M) hPM, tailRaw_sum_divisors_dirichlet s (P M) hPM z]
          push_cast; rfl
      _ = (oddAlphaConst (s ∪ P M) : ℂ) *
            ∏ p ∈ P M, (alphaP p : ℂ) * (A p z / (alphaP p : ℂ)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (oddAlphaConst (s ∪ P M) : ℂ) * ∏ p ∈ P M, A p z := by
          congr 1; apply Finset.prod_congr rfl
          intro p hp
          have ha0 : (alphaP p : ℂ) ≠ 0 := by
            have : 0 < alphaP p := by linarith [(alphaP_bounds (hPM p hp).2.1).1]
            exact_mod_cast this.ne'
          exact mul_div_cancel₀ _ ha0
  -- 3. prod_{p ∈ P M} A p z -> oddTail s z
  have hrange_atTop : Tendsto Finset.range atTop (atTop : Filter (Finset ℕ)) := by
    rw [tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup id + 1, fun M hM n hn => Finset.mem_range.mpr ?_⟩
    have := Finset.le_sup (f := id) hn; dsimp at this; omega
  have hprodA : Tendsto (fun M : ℕ => ∏ p ∈ P M, A p z) atTop (nhds (oddTail s z)) := by
    have hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s then A p z else 1) := by
      convert multipliable_A_cond (fun p => 2 < p ∧ p ∉ s) hz using 1
    have hcomp := hm.hasProd.comp hrange_atTop
    refine hcomp.congr fun M => ?_
    dsimp only [Function.comp_apply, P]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  -- 4. oddAlphaConst (s ∪ P M) -> 1
  have halpha_lim : Tendsto (fun M : ℕ => oddAlphaConst (s ∪ P M)) atTop (nhds 1) := by
    have hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ p ∉ s then alphaP p else 1) := by
      convert multipliable_alpha (fun p => p ∉ s) using 1
    have hprod_alpha : Tendsto (fun M : ℕ => ∏ p ∈ P M, alphaP p) atTop (nhds (oddAlphaConst s)) := by
      have hcomp := hm.hasProd.comp hrange_atTop
      refine hcomp.congr fun M => ?_
      dsimp only [Function.comp_apply, P]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hC0 : oddAlphaConst s ≠ 0 := (oddAlphaConst_pos s).ne'
    have hdiv : Tendsto (fun M : ℕ => oddAlphaConst s / ∏ p ∈ P M, alphaP p) atTop
        (nhds (oddAlphaConst s / oddAlphaConst s)) :=
      tendsto_const_nhds.div hprod_alpha hC0
    rw [div_self hC0] at hdiv
    refine hdiv.congr fun M => ?_
    have hPM : ∀ p ∈ P M, Nat.Prime p ∧ 2 < p ∧ p ∉ s := fun p hp => (Finset.mem_filter.mp hp).2
    have hne : (∏ p ∈ P M, alphaP p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by linarith [(alphaP_bounds (hPM p hp).2.1).1]
    rw [oddAlphaConst_split s (P M) hPM, mul_div_cancel_left₀ _ hne]
  have hRHS : Tendsto (fun M : ℕ => (oddAlphaConst (s ∪ P M) : ℂ) * ∏ p ∈ P M, A p z)
      atTop (nhds (oddTail s z)) := by
    simpa [one_mul] using (Complex.continuous_ofReal.continuousAt.tendsto.comp halpha_lim).mul hprodA
  have hLHS' : Tendsto (fun M : ℕ => (oddAlphaConst (s ∪ P M) : ℂ) * ∏ p ∈ P M, A p z)
      atTop (nhds (∑' n : ℕ, (tailCoeff s n : ℂ) * (n : ℂ) ^ (-z))) :=
    hLHS.congr hformula
  exact tendsto_nhds_unique hLHS' hRHS

-- Part 5: Putting together the full finite convolution and proving the main theorem

noncomputable def coeffP (p : ℕ) (d : ℕ) : ℝ :=
  if d = 1 then (p : ℝ) / ((p : ℝ) - 1)
  else if d = p then -((p : ℝ) + 1) / ((p : ℝ) - 1)
  else if d = p ^ 2 then 1 / ((p : ℝ) - 1)
  else 0

noncomputable def coeff2 (d : ℕ) : ℝ :=
  if d = 2 then 2 else if d = 4 then -1 else 0

noncomputable def coeff4 (d : ℕ) : ℝ :=
  if d = 2 then 4 else if d = 4 then -6 else if d = 8 then 2 else 0

private lemma exists_ramified_odd_conv (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p)
    {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg : Summable (fun n => |g n|)) :
    ∃ h : ℕ → ℝ, h 0 = 0 ∧
      Summable (fun n => |h n|) ∧
      (∑' n : ℕ, |h n|) ≤ (∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) * (∑' m : ℕ, |g m|) ∧
      ∀ z : ℂ, 0 ≤ z.re →
        (∑' n : ℕ, (h n : ℂ) * (n : ℂ) ^ (-z)) =
          (∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)) *
            (∑' m : ℕ, (g m : ℂ) * (m : ℂ) ^ (-z)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨g, hg0, hg, by simp, fun z _ => by simp⟩
  | insert p Q hp ih =>
    have hp2 : 2 < p := hS p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, 2 < q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rcases ih hQ with ⟨hQ_fn, hQ0, hQ_sum, hQ_l1, hQ_dir⟩
    let Fp : Finset ℕ := {1, p, p ^ 2}
    have hFp_pos : ∀ d ∈ Fp, 1 ≤ d := by
      intro d hd
      simp only [Fp, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · omega
      · omega
      · nlinarith
    have h1not : (1 : ℕ) ∉ ({p, p ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have : 1 < p ^ 2 := by nlinarith
      omega
    have hpnot : p ∉ ({p ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; nlinarith
    have hL1_p : (∑ d ∈ Fp, |coeffP p d|) = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
      dsimp only [Fp]
      rw [Finset.sum_insert h1not, Finset.sum_insert hpnot, Finset.sum_singleton]
      unfold coeffP
      have hp1 : p ≠ 1 := by omega
      have hp2ne1 : p ^ 2 ≠ 1 := by nlinarith
      have hp2nep : p ^ 2 ≠ p := by nlinarith
      simp only [ite_true, hp1, hp2ne1, hp2nep, ite_false]
      have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have hden : 0 < (p : ℝ) - 1 := by linarith
      rw [abs_of_nonneg (show 0 ≤ (p : ℝ) / ((p : ℝ) - 1) by positivity),
        neg_div, abs_neg,
        abs_of_nonneg (show 0 ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) by positivity),
        abs_of_nonneg (show 0 ≤ 1 / ((p : ℝ) - 1) by positivity)]
      field_simp [hden.ne']; ring
    have hDir_p : ∀ z : ℂ, (∑ d ∈ Fp, (coeffP p d : ℂ) * (d : ℂ) ^ (-z)) =
        A p z - (p : ℂ) ^ (-z) * B p z := by
      intro z
      dsimp only [Fp]
      rw [Finset.sum_insert h1not, Finset.sum_insert hpnot, Finset.sum_singleton]
      unfold coeffP
      have hp1 : p ≠ 1 := by omega
      have hp2ne1 : p ^ 2 ≠ 1 := by nlinarith
      have hp2nep : p ^ 2 ≠ p := by nlinarith
      simp only [ite_true, hp1, hp2ne1, hp2nep, ite_false]
      rw [A_sub_cpow_mul_B_poly (by omega) z]
      norm_num
      ring
    have hconv := summable_abs_finConv hFp_pos (coeffP p) hQ_sum
    refine ⟨finConv Fp (coeffP p) hQ_fn, finConv_zero hQ0, hconv.1, ?_, ?_⟩
    · rw [Finset.prod_insert hp, mul_assoc]
      have hfac_nn : 0 ≤ 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        have : 0 < (p : ℝ) - 1 := by linarith
        positivity
      calc
        (∑' n : ℕ, |finConv Fp (coeffP p) hQ_fn n|)
          ≤ (∑ d ∈ Fp, |coeffP p d|) * (∑' m : ℕ, |hQ_fn m|) := hconv.2
        _ = (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) * (∑' m : ℕ, |hQ_fn m|) := by rw [hL1_p]
        _ ≤ (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) *
              ((∏ q ∈ Q, 2 * ((q : ℝ) + 1) / ((q : ℝ) - 1)) * (∑' m : ℕ, |g m|)) :=
            mul_le_mul_of_nonneg_left hQ_l1 hfac_nn
    · intro z hz
      rw [tsum_finConv_dirichlet hFp_pos (coeffP p) hQ0 hQ_sum hz, hDir_p z, hQ_dir z hz,
        Finset.prod_insert hp, mul_assoc]

private lemma main_result (N : ℕ) (hN : 2 ≤ N) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧
      Summable (fun n => |a n|) ∧
      (∑' n : ℕ, a n / (n : ℝ)) = 0 ∧
      (∑' n : ℕ, |a n|) ≤ (18 + (if 4 ∣ N then 72 else 18) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ∧
      ∀ z : ℂ, 0 ≤ z.re →
        (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-z)) =
          ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
            Delta q * (q : ℂ) ^ (-z) * E q z := by
  set S := N.primeFactors.filter (fun p => 2 < p)
  -- 1. Build f_E1 for E(1, z) = A 2 z * oddTail ∅ z
  let F2 : Finset ℕ := {2, 4}
  have hF2_pos : ∀ d ∈ F2, 1 ≤ d := by
    intro d hd; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> omega
  have hF2_l1 : (∑ d ∈ F2, |coeff2 d|) = 3 := by
    simp only [F2, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, coeff2]
    norm_num
  have hF2_dir : ∀ z : ℂ, (∑ d ∈ F2, (coeff2 d : ℂ) * (d : ℂ) ^ (-z)) = A 2 z := by
    intro z
    simp only [F2, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, coeff2]
    rw [A_two_poly z]; norm_num
  let f1 : ℕ → ℝ := finConv F2 coeff2 (tailCoeff ∅)
  have hf1_0 : f1 0 = 0 := finConv_zero (tailCoeff_zero ∅)
  have hf1_abs := summable_abs_finConv hF2_pos coeff2 (summable_abs_tailCoeff ∅).1
  have hf1_l1 : (∑' n : ℕ, |f1 n|) ≤ 18 := by
    have h6 := (summable_abs_tailCoeff ∅).2
    have hle := hf1_abs.2
    rw [hF2_l1] at hle
    linarith
  have hf1_dir : ∀ z : ℂ, 0 ≤ z.re →
      (∑' n : ℕ, (f1 n : ℂ) * (n : ℂ) ^ (-z)) = A 2 z * oddTail ∅ z := by
    intro z hz
    rw [tsum_finConv_dirichlet hF2_pos coeff2 (tailCoeff_zero ∅) (summable_abs_tailCoeff ∅).1 hz,
      hF2_dir z, tsum_tailCoeff_dirichlet ∅ hz]
  -- 2. Build h_odd for (∏ p ∈ S, A p z - p^{-z} B p z) * oddTail S z
  rcases exists_ramified_odd_conv S (fun p hp => (Finset.mem_filter.mp hp).2)
      (tailCoeff_zero S) (summable_abs_tailCoeff S).1 with
    ⟨h_odd, h_odd0, h_odd_sum, h_odd_l1, h_odd_dir⟩
  -- 3. Convolve with p=2 factor (coeff4 if 4 ∣ N else coeff2)
  let F4 : Finset ℕ := {2, 4, 8}
  have hF4_pos : ∀ d ∈ F4, 1 ≤ d := by
    intro d hd; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hF4_l1 : (∑ d ∈ F4, |coeff4 d|) = 12 := by
    simp only [F4, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({8} : Finset ℕ)),
      Finset.sum_singleton, coeff4]
    norm_num
  have hF4_dir : ∀ z : ℂ, (∑ d ∈ F4, (coeff4 d : ℂ) * (d : ℂ) ^ (-z)) =
      A 2 z - (4 : ℂ) ^ (-z) * B 2 z := by
    intro z
    simp only [F4, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({8} : Finset ℕ)),
      Finset.sum_singleton, coeff4]
    rw [A_two_sub_four_poly z]; norm_num; ring
  let f2 : ℕ → ℝ := if 4 ∣ N then finConv F4 coeff4 h_odd else finConv F2 coeff2 h_odd
  have hf2_0 : f2 0 = 0 := by
    dsimp only [f2]; split_ifs <;> exact finConv_zero h_odd0
  have hf2_sum : Summable (fun n => |f2 n|) := by
    dsimp only [f2]; split_ifs
    · exact (summable_abs_finConv hF4_pos coeff4 h_odd_sum).1
    · exact (summable_abs_finConv hF2_pos coeff2 h_odd_sum).1
  have hprodS_nn : 0 ≤ ∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  have hodd_le : (∑' n : ℕ, |h_odd n|) ≤ 6 * ∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    have h6 := (summable_abs_tailCoeff S).2
    calc
      (∑' n : ℕ, |h_odd n|)
        ≤ (∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) * (∑' m : ℕ, |tailCoeff S m|) := h_odd_l1
      _ ≤ (∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) * 6 :=
          mul_le_mul_of_nonneg_left h6 hprodS_nn
      _ = 6 * ∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := mul_comm _ _
  have hf2_l1 : (∑' n : ℕ, |f2 n|) ≤
      (if 4 ∣ N then (72 : ℝ) else 18) * ∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    dsimp only [f2]; split_ifs with h4
    · have hle := (summable_abs_finConv hF4_pos coeff4 h_odd_sum).2
      rw [hF4_l1] at hle
      linarith
    · have hle := (summable_abs_finConv hF2_pos coeff2 h_odd_sum).2
      rw [hF2_l1] at hle
      linarith
  have hf2_dir : ∀ z : ℂ, 0 ≤ z.re →
      (∑' n : ℕ, (f2 n : ℂ) * (n : ℂ) ^ (-z)) =
        oddTail S z *
          (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) *
          (∏ p ∈ S, (A p z - (p : ℂ) ^ (-z) * B p z)) := by
    intro z hz
    dsimp only [f2]; split_ifs with h4
    · rw [tsum_finConv_dirichlet hF4_pos coeff4 h_odd0 h_odd_sum hz, hF4_dir z, h_odd_dir z hz,
        tsum_tailCoeff_dirichlet S hz]
      ring
    · rw [tsum_finConv_dirichlet hF2_pos coeff2 h_odd0 h_odd_sum hz, hF2_dir z, h_odd_dir z hz,
        tsum_tailCoeff_dirichlet S hz]
      ring
  -- 4. Set a = f2 - f1
  let a : ℕ → ℝ := fun n => f2 n - f1 n
  have ha0 : a 0 = 0 := by simp [a, hf2_0, hf1_0]
  have ha_sum : Summable (fun n => |a n|) := by
    refine (hf2_sum.add hf1_abs.1).of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    exact abs_sub (f2 n) (f1 n)
  have ha_l1 : (∑' n : ℕ, |a n|) ≤
      18 + (if 4 ∣ N then (72 : ℝ) else 18) * ∏ p ∈ S, 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    calc
      (∑' n : ℕ, |a n|)
        ≤ ∑' n : ℕ, (|f2 n| + |f1 n|) :=
          ha_sum.tsum_le_tsum (fun n => abs_sub (f2 n) (f1 n)) (hf2_sum.add hf1_abs.1)
      _ = (∑' n : ℕ, |f2 n|) + (∑' n : ℕ, |f1 n|) := hf2_sum.tsum_add hf1_abs.1
      _ ≤ _ := by linarith
  have ha_dir : ∀ z : ℂ, 0 ≤ z.re →
      (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-z)) =
        ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-z) * E q z := by
    intro z hz
    have hs1 := summable_dirichlet_of_abs hf1_0 hf1_abs.1 hz
    have hs2 := summable_dirichlet_of_abs hf2_0 hf2_sum hz
    have heq : (fun n : ℕ => (a n : ℂ) * (n : ℂ) ^ (-z)) =
        fun n : ℕ => (f2 n : ℂ) * (n : ℂ) ^ (-z) - (f1 n : ℂ) * (n : ℂ) ^ (-z) := by
      funext n; dsimp only [a]; push_cast; ring
    rw [heq, hs2.tsum_sub hs1, hf2_dir z hz, hf1_dir z hz, filter_ge_three_sum_eq_factored hN hz]
  have ha_zero_moment : (∑' n : ℕ, a n / (n : ℝ)) = 0 := by
    have h1 := ha_dir 1 (by norm_num)
    have hRHS0 : (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-(1 : ℂ)) * E q 1) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [E_at_one_eq_zero (Finset.mem_filter.mp hq).2, mul_zero]
    rw [hRHS0] at h1
    have hcast : (∑' n : ℕ, ((a n / (n : ℝ) : ℝ) : ℂ)) =
        ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) := by
      congr 1; funext n
      by_cases hn : n = 0
      · subst hn; simp [ha0]
      · rw [Complex.cpow_neg_one, div_eq_mul_inv]; push_cast; rfl
    have hC0 : ((∑' n : ℕ, a n / (n : ℝ) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_tsum, hcast, h1]
    exact Complex.ofReal_eq_zero.mp hC0
  exact ⟨a, ha0, ha_sum, ha_zero_moment, ha_l1, ha_dir⟩

end AlpogeRouteParityEffectiveEndpointDirichletCoeffsAux

theorem Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.DirichletCoeffs.main : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ)^(-z))/((p : ℂ)-1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1-(p : ℂ)^(-1+z))*(1-(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1
    ∀ N : ℕ, 2 ≤ N → ∃ a : ℕ → ℝ, a 0 = 0 ∧
      Summable (fun n => |a n|) ∧
      (∑' n : ℕ, a n/(n : ℝ)) = 0 ∧
      (∑' n : ℕ, |a n|) ≤ (18 + (if 4 ∣ N then 72 else 18) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          2*((p : ℝ)+1)/((p : ℝ)-1)) ∧
      ∀ z : ℂ, 0 ≤ z.re →
        (∑' n : ℕ, (a n : ℂ)*(n : ℂ)^(-z)) =
          ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
            Delta q * (q : ℂ)^(-z) * E q z) := by
  dsimp only
  exact AlpogeRouteParityEffectiveEndpointDirichletCoeffsAux.main_result
