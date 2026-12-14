import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunBlocks
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveLayers

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SieveBlocks.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Brun weights for small primes

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- BrunWeights -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Finset
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates

private theorem odd_prod_of_odd (S : Finset ℕ) (hs : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp]
    exact (hs p (mem_insert_self _ _)).mul (ih (fun q hq => hs q (mem_insert_of_mem hq)))

open scoped Classical in
def brunBlockWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0,
    by simp⟩

private theorem brunBlockWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) {n : ℕ} (hn : n ≠ 0) :
    brunBlockWeight P k n = ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0 := by
  classical
  simp [brunBlockWeight, hn]

theorem brunBlockWeight_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (n : ℕ) :
    |brunBlockWeight P k n| ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  rw [brunBlockWeight_apply P k hn]
  by_cases h : ∃ f ∈ choices P k, selectedProduct f = n
  · obtain ⟨f, hf, hfn⟩ := h
    rw [sum_eq_single_of_mem f hf, ite_eq_left hfn, abs_sign]
    intro g hg hgf
    exact ite_eq_right (fun he => hgf (choices_product_injOn P hP hdisj k hg hf (he.trans hfn.symm)))
  · rw [sum_eq_zero (fun f hf => ite_eq_right (fun he => h ⟨f, hf, he⟩))]
    norm_num

theorem brunBlockWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    ∀ n, ¬ (Odd n ∧ n ≤ U) → brunBlockWeight P k n = 0 := by
  classical
  intro n hn
  by_cases hzero : n = 0
  · simp [hzero]
  rw [brunBlockWeight_apply P k hzero]
  apply sum_eq_zero
  intro f hf
  apply ite_eq_right
  rintro rfl
  have hodd : Odd (selectedProduct f) := by
    apply odd_prod_of_odd
    intro p hp
    obtain ⟨j, _, hpf⟩ := mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  exact hn ⟨hodd, by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩

private theorem sum_brunBlockWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (S : Finset ℕ) (a : ℕ → ℝ)
    (hS : ∀ n ∈ S, n ≠ 0) :
    ∑ n ∈ S, brunBlockWeight P k n * a n =
      ∑ f ∈ choices P k, if selectedProduct f ∈ S then sign f * a (selectedProduct f) else 0 := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ f ∈ choices P k, (if selectedProduct f = n then sign f else 0) * a n := by
      apply sum_congr rfl
      intro n hn
      rw [brunBlockWeight_apply P k (hS n hn), sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      by_cases h : selectedProduct f ∈ S
      · rw [sum_eq_single_of_mem _ h, ite_eq_left h, ite_eq_left rfl]
        intro n _ hne
        simp [Ne.symm hne]
      · rw [ite_eq_right h]
        apply sum_eq_zero
        intro n hn
        have hne : selectedProduct f ≠ n := fun e => h (e ▸ hn)
        simp [hne]

theorem brunBlockWeight_divisorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (brunBlockWeight P k) m = FareyBrun.box P (fun p => if p ∣ m then 1 else 0) k := by
  classical
  have hsum := sum_brunBlockWeight P k m.divisors (fun _ => 1) (fun n hn =>
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hn).1 (Nat.pos_of_ne_zero hm)).ne')
  simp only [mul_one] at hsum
  rw [divisorSum, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply sum_congr rfl
  intro f hf
  have hiff : selectedProduct f ∈ m.divisors ↔ ∀ j p, p ∈ f j → p ∣ m := by
    rw [Nat.mem_divisors, and_iff_left hm]
    constructor
    · intro h j p hp
      exact (dvd_prod_of_mem _ (mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)).trans h
    · intro h
      have hsub : selected f ⊆ m.primeFactors := by
        intro p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hp
        exact Nat.mem_primeFactors.mpr ⟨selected_primes hP hf p hp, h j p hpj, hm⟩
      exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  by_cases h : selectedProduct f ∈ m.divisors
  · have hp : (∏ j, ∏ p ∈ f j, if p ∣ m then (1 : ℝ) else 0) = 1 :=
      prod_eq_one (fun j _ => prod_eq_one (fun p hp => ite_eq_left (hiff.mp h j p hp)))
    rw [ite_eq_left h, hp, mul_one]
  · have hfail : ¬ ∀ j p, p ∈ f j → p ∣ m := fun hn => h (hiff.mpr hn)
    push Not at hfail
    obtain ⟨j, p, hp, hpn⟩ := hfail
    have hp0 : (∏ j, ∏ p ∈ f j, if p ∣ m then (1 : ℝ) else 0) = 0 :=
      prod_eq_zero (mem_univ j) (prod_eq_zero hp (ite_eq_right hpn))
    rw [ite_eq_right h, hp0, mul_zero]

def brunUpperWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : ArithmeticFunction ℝ :=
  brunBlockWeight P (fun j => 2 * r j)

def brunLowerWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : ArithmeticFunction ℝ :=
  let k := fun j => 2 * r j
  ⟨fun n => brunBlockWeight P k n - ∑ j,
    (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n), by simp⟩

/-- The block coefficients satisfy the two pointwise sieve inequalities. -/
theorem brunWeights_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (brunLowerWeight P r) m ≤ (if ∀ j p, p ∈ P j → ¬ p ∣ m then 1 else 0) ∧
    (if ∀ j p, p ∈ P j → ¬ p ∣ m then 1 else 0) ≤ divisorSum (brunUpperWeight P r) m := by
  classical
  let k := fun j => 2 * r j
  let w := fun p : ℕ => if p ∣ m then (1 : ℝ) else 0
  have hLower : divisorSum (brunLowerWeight P r) m = FareyBrun.lower P w r := by
    change (∑ d ∈ m.divisors, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d))) = _
    rw [sum_sub_distrib, sum_comm]
    have hs : (∑ j, ∑ d ∈ m.divisors,
        (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) =
        ∑ j, (divisorSum (brunBlockWeight P k) m -
          divisorSum (brunBlockWeight P (Function.update k j (k j + 1))) m) :=
      sum_congr rfl (fun _ _ => sum_sub_distrib _ _)
    rw [hs]
    change divisorSum (brunBlockWeight P k) m - ∑ j,
      (divisorSum (brunBlockWeight P k) m - divisorSum (brunBlockWeight P (Function.update k j (k j + 1))) m) = _
    simp only [brunBlockWeight_divisorSum P _ hP hm, FareyBrun.lower, k, w]
  refine ⟨hLower ▸ FareyBrun.lower_indicator P (fun p => p ∣ m) r, ?_⟩
  rw [brunUpperWeight, brunBlockWeight_divisorSum P _ hP hm]
  change _ ≤ ∏ j, truncation (P j) w (2 * r j)
  have hw (p : ℕ) : 0 ≤ w p ∧ w p ≤ 1 := by unfold w; split <;> norm_num
  have hlocal (j : ι) : (∏ p ∈ P j, (1 - w p)) ≤ truncation (P j) w (2 * r j) := by
    simpa [pow_mul, sub_nonneg] using (bonferroni (P j) w (fun p _ => hw p) (2 * r j)).1
  have hprod := prod_le_prod₀ (s := (univ : Finset ι))
    (fun j _ => prod_nonneg (fun p _ => sub_nonneg.mpr (hw p).2)) (fun j _ => hlocal j)
  by_cases hall : ∀ j p, p ∈ P j → ¬ p ∣ m
  · have he : (∏ j, ∏ p ∈ P j, (1 - w p)) = 1 := by
      apply prod_eq_one
      intro j _
      apply prod_eq_one
      intro p hp
      simp [w, hall j p hp]
    rw [ite_eq_left hall]
    rwa [he] at hprod
  · rw [ite_eq_right hall]
    have hz : 0 ≤ ∏ j, ∏ p ∈ P j, (1 - w p) :=
      prod_nonneg (fun j _ => prod_nonneg (fun p _ => sub_nonneg.mpr (hw p).2))
    exact hz.trans hprod

theorem brunBlockWeight_totient_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    oddTotientMass U (brunBlockWeight P k) = FareyBrun.box P (fun p => 1 / ((p : ℝ) - 1)) k := by
  classical
  have hsum := sum_brunBlockWeight P k (oddModuli U) (fun n => 1 / n.totient)
    (fun n hn => (by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega))
  simp only [mul_one_div] at hsum
  rw [oddTotientMass, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply sum_congr rfl
  intro f hf
  have hpr := selected_primes (fun j p hp => (hP j p hp).1) hf
  have hodd (p : ℕ) (hp : p ∈ selected f) : Odd p := by
    obtain ⟨j, _, hpf⟩ := mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  have hmem : selectedProduct f ∈ oddModuli U := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨selectedProduct_pos (fun j p hp => (hP j p hp).1) hf,
      by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩,
      odd_prod_of_odd _ hodd⟩
  rw [ite_eq_left hmem]
  have htot (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hps (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
      have hpp := hs p (mem_insert_self _ _)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hps q hq)).mpr (fun e => hp (e ▸ hq))
      rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp, ih hps]
  have hdis' : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro j _ k' _ hjk
    exact disjoint_left.mpr (fun p hpj hpk =>
      disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k').1 hpk))
  have hmass : (1 : ℝ) / (selectedProduct f).totient =
      ∏ j, ∏ p ∈ f j, 1 / ((p : ℝ) - 1) := by
    calc
      _ = ∏ p ∈ selected f, 1 / ((p : ℝ) - 1) := by
        unfold selectedProduct
        rw [htot _ hpr, Nat.cast_prod, one_div, ← prod_inv_distrib]
        apply prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one, one_div]
      _ = _ := prod_biUnion hdis'
  rw [← mul_one_div, hmass]

private theorem block_budget_mono {ι : Type*} [Fintype ι] (B : ι → ℝ) (hB : ∀ j, 1 ≤ B j)
    {k l : ι → ℕ} (h : ∀ j, k j ≤ l j) : (∏ j, B j ^ k j) ≤ ∏ j, B j ^ l j :=
  prod_le_prod₀ (fun j _ => pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hB j)) _)
    (fun j _ => pow_le_pow_right₀ (hB j) (h j))

private theorem update_budget_le {ι : Type*} [DecidableEq ι] (k : ι → ℕ) (j i : ι) :
    Function.update k j (k j + 1) i ≤ k i + 1 := by
  by_cases h : i = j
  · subst i; simp
  · simp [Function.update_of_ne h]

theorem brunWeights_supported {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) :
    ∀ n, ¬ (Odd n ∧ n ≤ U) → brunLowerWeight P r n = 0 ∧ brunUpperWeight P r n = 0 := by
  intro n hn
  let k := fun j => 2 * r j
  have hbase := brunBlockWeight_support P k hP hdisj U B hB hbound
    ((block_budget_mono B hB (fun j => Nat.le_succ (k j))).trans hbudget) n hn
  have hstep (j : ι) := brunBlockWeight_support P (Function.update k j (k j + 1)) hP hdisj U B hB hbound
    ((block_budget_mono B hB (update_budget_le k j)).trans hbudget) n hn
  refine ⟨?_, hbase⟩
  change brunBlockWeight P k n - ∑ j,
      (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n) = 0
  simp [hbase, hstep]

/-- The two arithmetic-function weights inherit the precise relative Euler
    product bounds from the finite block sieve. -/
theorem brunWeights_totient_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) (e : ℝ)
    (htail : let w := fun p : ℕ => 1 / ((p : ℝ) - 1);
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ e) :
    let V := ∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))
    V * (1 - e * Real.exp e) ≤ oddTotientMass U (brunLowerWeight P r) ∧
      oddTotientMass U (brunUpperWeight P r) ≤ V * Real.exp e ∧
      V ≤ oddTotientMass U (brunUpperWeight P r) ∧
      oddTotientMass U (brunLowerWeight P r) ≤ oddTotientMass U (brunUpperWeight P r) := by
  let k := fun j => 2 * r j
  let w := fun p : ℕ => 1 / ((p : ℝ) - 1)
  have hw (j : ι) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p < 1 := by
    have hp3 : 2 < p := by
      rcases (hP j p hp).1.eq_two_or_odd with h | _
      · have ho := (hP j p hp).2
        rw [h] at ho
        exact ((by decide : ¬ Odd (2 : ℕ)) ho).elim
      · have hl := (hP j p hp).1.two_le
        have hodd := (hP j p hp).2
        omega
    have hp3' : (2 : ℝ) < p := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ⟨one_div_nonneg.mpr hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
  have hbase := brunBlockWeight_totient_mass P k hP hdisj U B hB hbound
    ((block_budget_mono B hB (fun j => Nat.le_succ (k j))).trans hbudget)
  have hstep (j : ι) := brunBlockWeight_totient_mass P (Function.update k j (k j + 1)) hP hdisj U B hB hbound
    ((block_budget_mono B hB (update_budget_le k j)).trans hbudget)
  have hLower : oddTotientMass U (brunLowerWeight P r) = FareyBrun.lower P w r := by
    change (∑ d ∈ oddModuli U, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) / d.totient) = _
    simp_rw [sub_div, sum_div]
    rw [sum_sub_distrib, sum_comm]
    simp_rw [sub_div]
    have hs : (∑ j, ∑ d ∈ oddModuli U,
        (brunBlockWeight P k d / d.totient - brunBlockWeight P (Function.update k j (k j + 1)) d / d.totient)) =
        ∑ j, (oddTotientMass U (brunBlockWeight P k) -
          oddTotientMass U (brunBlockWeight P (Function.update k j (k j + 1)))) :=
      sum_congr rfl (fun _ _ => sum_sub_distrib _ _)
    rw [hs]
    change oddTotientMass U (brunBlockWeight P k) - ∑ j,
      (oddTotientMass U (brunBlockWeight P k) -
        oddTotientMass U (brunBlockWeight P (Function.update k j (k j + 1)))) = _
    simp only [hbase, hstep, FareyBrun.lower, k, w]
  have hUpper : oddTotientMass U (brunUpperWeight P r) = FareyBrun.box P w k := hbase
  rw [hLower, hUpper]
  have hprod (j : ι) : 0 ≤ ∏ p ∈ P j, (1 - w p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hw j p hp).2.le)
  have hloc (j : ι) : (∏ p ∈ P j, (1 - w p)) ≤ truncation (P j) w (2 * r j) := by
    simpa [pow_mul, sub_nonneg] using
      (bonferroni (P j) w (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (2 * r j)).1
  refine ⟨FareyBrun.lower_model P r w hw e htail, ?_, ?_, ?_⟩
  · exact (product_truncation_upper P w hw r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) (prod_nonneg (fun j _ => hprod j)))
  · exact prod_le_prod₀ (fun j _ => hprod j) (fun j _ => hloc j)
  · rw [FareyBrun.lower_as_error]
    exact sub_le_self _ (sum_nonneg (fun j _ => mul_nonneg
      (elementary_nonneg _ _ (fun p hp => (hw j p hp).1) _)
      (prod_nonneg (fun i _ => (hprod i).trans (hloc i)))))

private theorem brun_choices_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {k l : ι → ℕ} (h : ∀ j, k j ≤ l j) : choices P k ⊆ choices P l := by
  intro f hf
  exact mem_choices.mpr (fun j => ⟨(mem_choices.mp hf j).1, (mem_choices.mp hf j).2.trans (h j)⟩)

theorem brunLowerWeight_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (n : ℕ) :
    |brunLowerWeight P r n| ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let k := fun j => 2 * r j
  let l := fun j => k j + 1
  let extend := fun j => Function.update k j (k j + 1)
  have hkl : ∀ j, k j ≤ l j := fun _ => Nat.le_succ _
  have hle (j i : ι) : extend j i ≤ l i := update_budget_le k j i
  have hge (j i : ι) : k i ≤ extend j i := by
    by_cases hi : i = j
    · subst i; simp [extend]
    · simp [extend, Function.update_of_ne hi]
  change |brunBlockWeight P k n - ∑ j,
    (brunBlockWeight P k n - brunBlockWeight P (extend j) n)| ≤ 1
  by_cases h : ∃ f ∈ choices P l, selectedProduct f = n
  · obtain ⟨f, hf, hfn⟩ := h
    have he (s : ι → ℕ) (hs : ∀ j, s j ≤ l j) :
        brunBlockWeight P s n = if f ∈ choices P s then sign f else 0 := by
      rw [brunBlockWeight_apply P s hn]
      have huniq (g : ι → Finset ℕ) (hg : g ∈ choices P s) (hgn : selectedProduct g = n) : g = f :=
        choices_product_injOn P hP hdisj l (brun_choices_mono P hs hg) hf (hgn.trans hfn.symm)
      by_cases hf' : f ∈ choices P s
      · rw [sum_eq_single_of_mem f hf', ite_eq_left hf', ite_eq_left hfn]
        exact fun g hg hgf => ite_eq_right (fun hgn => hgf (huniq g hg hgn))
      · rw [ite_eq_right hf']
        exact sum_eq_zero (fun g hg => ite_eq_right (fun hgn => hf' ((huniq g hg hgn) ▸ hg)))
    simp_rw [he k hkl, he (extend _) (hle _)]
    by_cases hk : f ∈ choices P k
    · have hu (j : ι) : f ∈ choices P (extend j) := brun_choices_mono P (hge j) hk
      simp [hk, hu, abs_sign]
    · by_cases hsome : ∃ j, f ∈ choices P (extend j)
      · obtain ⟨j, hj⟩ := hsome
        have huniq (i : ι) (hne : i ≠ j) : f ∉ choices P (extend i) := by
          intro hi
          apply hk
          apply mem_choices.mpr
          intro a
          refine ⟨(mem_choices.mp hj a).1, ?_⟩
          by_cases ha : a = j
          · subst a
            simpa only [extend, Function.update_of_ne (Ne.symm hne)] using (mem_choices.mp hi j).2
          · simpa only [extend, Function.update_of_ne ha] using (mem_choices.mp hj a).2
        simp only [hk, ite_false, zero_sub]
        rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj, neg_neg, abs_sign]
        exact fun i _ hij => by simp only [ite_eq_right (huniq i hij), neg_zero]
      · have hout (j : ι) : f ∉ choices P (extend j) := fun hj => hsome ⟨j, hj⟩
        simp [hk, hout]
  · have he (s : ι → ℕ) (hs : ∀ j, s j ≤ l j) : brunBlockWeight P s n = 0 := by
      rw [brunBlockWeight_apply P s hn]
      exact sum_eq_zero (fun f hf => ite_eq_right (fun hfn => h ⟨f, brun_choices_mono P hs hf, hfn⟩))
    simp [he k hkl, fun j => he (extend j) (hle j)]

private theorem brunBlockWeight_primeSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {n p : ℕ} (hp : p ∈ n.primeFactors) (hn : brunBlockWeight P k n ≠ 0) :
    p ∈ univ.biUnion P := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  rw [brunBlockWeight_apply P k hn0] at hn
  obtain ⟨f, hf, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : selectedProduct f = n := by by_contra! h; exact hterm (ite_eq_right h)
  have hpf : n.primeFactors = selected f := he ▸ Nat.primeFactors_prod (selected_primes hP hf)
  obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hpf ▸ hp)
  exact mem_biUnion.mpr ⟨j, mem_univ _, (mem_choices.mp hf j).1 hpj⟩

theorem brunWeights_primeSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ¬ p ∈ univ.biUnion P → brunLowerWeight P r n = 0 ∧ brunUpperWeight P r n = 0 := by
  classical
  intro hnot
  have hzero (k : ι → ℕ) : brunBlockWeight P k n = 0 := by
    by_contra! hne
    exact hnot (brunBlockWeight_primeSupport P k hP hp hne)
  constructor
  · let k := fun j => 2 * r j
    change brunBlockWeight P k n - ∑ j,
      (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n) = 0
    simp [hzero]
  · exact hzero _

end
end Dyadic2k.RI.ForBaseTwo
end

/- BrunControls -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Filter Finset
open ErdosStraus.BrunHooley

private theorem exp_neg_bound_of_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 1 / 2) {C : ℝ} (hC : (∑ p ∈ s, w p) ≤ C) :
    Real.exp (-2 * C) ≤ ∏ p ∈ s, (1 - w p) := by
  have hpoint (p : ι) (hp : p ∈ s) : Real.exp (-2 * w p) ≤ 1 - w p := by
    obtain ⟨h₀, h₁⟩ := hw p hp
    have hpos : 0 < 1 - w p := by linarith
    have hs := Real.one_sub_inv_le_log_of_pos hpos
    apply (Real.le_log_iff_exp_le hpos).mp
    apply le_trans _ hs
    have hAlg : 1 / (1 - w p) ≤ 1 + 2 * w p := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_nonneg h₀ (show 0 ≤ 1 - 2 * w p by linarith)]
    rw [inv_eq_one_div]
    linarith
  calc
    _ ≤ Real.exp (∑ p ∈ s, -2 * w p) := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hC (by norm_num))
    _ = ∏ p ∈ s, Real.exp (-2 * w p) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpoint

private theorem factorial_tail_uniform {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, (∑ j ∈ range M,
      C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) ≤ ε := by
  let f := fun j : ℕ => C ^ j / (j.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial C
  have hnon (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hf.hasSum.tendsto_sum_nat.eventually_const_lt (show (∑' n, f n) - ε < ∑' n, f n by linarith))
  refine ⟨L, fun M => ?_⟩
  let g := fun j : ℕ => 2 * (L + j) + 1
  let T := (range M).image g
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hdis : Disjoint (range L) T := by
    rw [disjoint_left]
    intro j hj hi
    obtain ⟨i, _, hij⟩ := mem_image.mp hi
    have hjL := mem_range.mp hj
    dsimp [g] at hij
    omega
  have hsum := hf.sum_le_tsum (range L ∪ T) (fun n _ => hnon n)
  rw [sum_union hdis] at hsum
  change (∑ j ∈ range M, f (g j)) ≤ ε
  rw [← sum_image (fun a _ b _ hab => hg hab)]
  exact (by linarith only [hsum, hL L le_rfl] : (∑ n ∈ T, f n) ≤ ε)

/-- A common bound on each block's local density gives an arbitrarily small
    total omitted factorial tail with truncation ranks increasing by one. -/
theorem brun_tail_arbitrarily_small (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, ∀ (P : Fin M → Finset ℕ) (w : ℕ → ℝ),
      (∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 1 / 2) →
      (∀ j, (∑ p ∈ P j, w p) ≤ C) →
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p))) ≤ ε := by
  obtain ⟨L, hL⟩ := factorial_tail_uniform hC (mul_pos hε (Real.exp_pos (-2 * C)))
  refine ⟨L, ?_⟩
  intro M P w hw hbound
  have hV (j : Fin M) := exp_neg_bound_of_sum (P j) w (hw j) (hbound j)
  calc
    _ ≤ ∑ j : Fin M, (C ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / Real.exp (-2 * C) := by
      apply sum_le_sum
      intro j _
      have hn : 0 ≤ ∑ p ∈ P j, w p := sum_nonneg (fun p hp => (hw j p hp).1)
      apply div_le_div₀ (by positivity) _ (Real.exp_pos _) (hV j)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (hbound j) _) (by positivity)
    _ ≤ _ := by
      rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) M]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (hL M)

/-- Geometric prime blocks with these truncation ranks have bounded total
    multiplicative support, uniformly in the number of blocks. -/
theorem brun_geometric_budget (z : ℝ) (hz : 1 ≤ z) (L M : ℕ) :
    (∏ j : Fin M, FareyBrun.edge z j.val ^ (2 * (L + j.val) + 1)) ≤
      z ^ (8 * ((L : ℝ) + 1)) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  simp only [FareyBrun.edge, ← Real.exp_nat_mul, ← Real.exp_sum]
  rw [Real.rpow_def_of_pos hz0]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) ≤
      8 * ((L : ℝ) + 1) := by
    calc
      _ ≤ ∑ j : Fin M, ((L : ℝ) + 1) * ((2 * (j.val + 1 : ℝ)) / 2 ^ j.val) := by
        apply sum_le_sum
        intro j _
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) j.val)]
      _ ≤ _ := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (2 * (j + 1 : ℝ)) / 2 ^ j) M, mul_comm (8 : ℝ)]
        exact mul_le_mul_of_nonneg_left (weighted_geometric_budget M) (by positivity)
  calc
    _ = Real.log z * (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.log_nonneg hz)

end
end Dyadic2k.RI.ForBaseTwo
end

/- SmallPrimeSieve -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Filter Finset
open Dyadic2k.P3star (primeInterval)
open Dyadic2k.P3star.ForBaseTwo (primeInterval_reciprocal_le primeCounting_eventually_le)

def oddPrimesUpTo (z : ℕ) : Finset ℕ := (range (z + 1)).filter (fun p => p.Prime ∧ Odd p)

def primePresieveBlock (z : ℕ) (j : Fin (FareyBrun.blockCount z)) : Finset ℕ :=
  (oddPrimesUpTo z).filter (fun p =>
    FareyBrun.edge z (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge z j.val)

theorem primePresieveBlock_disjoint {z : ℕ} (hz : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) =>
      Disjoint (primePresieveBlock z i) (primePresieveBlock z j)) := by
  intro i j hne
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi2 := (mem_filter.mp hi).2
  have hj2 := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
  · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz (by omega : i.val + 1 ≤ j.val)))) hi2.1
  · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz (by omega : j.val + 1 ≤ i.val)))) hj2.1

theorem primePresieveBlock_cover {z : ℕ} (hz : 2 ≤ z) :
    Finset.univ.biUnion (primePresieveBlock z) = oddPrimesUpTo z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  · intro hp
    have hpPrime := (mem_filter.mp hp).2.1
    have hpLez := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < p
    let M := FareyBrun.blockCount z
    have hM : 0 < M := by dsimp [M, FareyBrun.blockCount]; omega
    have hlast : Q (M - 1) := by
      dsimp [Q]
      rw [Nat.sub_add_cancel hM]
      exact (FareyBrun.last_edge hz).trans_le h2p
    have hex : ∃ j, Q j := ⟨M - 1, hlast⟩
    let j := Nat.find hex
    have hlow : Q j := Nat.find_spec hex
    have hjle : j ≤ M - 1 := Nat.find_min' hex hlast
    have hupp : (p : ℝ) ≤ FareyBrun.edge z j := by
      by_cases hj0 : j = 0
      · rw [hj0, FareyBrun.edge]
        simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpLez
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        change ¬ FareyBrun.edge z (j - 1 + 1) < (p : ℝ) at hmin
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    exact mem_biUnion.mpr ⟨⟨j, by omega⟩, mem_univ _, mem_filter.mpr ⟨hp, hlow, hupp⟩⟩

private theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 ∧
      1 / ((p : ℝ) - 1) ≤ 2 / p := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  apply (div_le_div_iff₀ hpos (by linarith : (0 : ℝ) < p)).mpr
  linarith

private theorem primeSquareBlock_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Odd p ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ L ^ 2) →
      (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (primeCounting_eventually_le 1 (by norm_num))
  let B := max X (Real.exp 1)
  let C : ℝ := max 8 ((⌊B ^ 2⌋₊ + 1 : ℕ) : ℝ)
  have hB : 1 < B := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_right _ _)
  refine ⟨C, (by norm_num : (0 : ℝ) ≤ 8).trans (le_max_left _ _), ?_⟩
  intro L hL P hp
  by_cases hLB : B ≤ L
  · have hL' := hB.trans_le hLB
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL, mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L - 1)]
    have hpi := primeInterval_reciprocal_le hL' hLsq (B := 2)
      (fun x hx => by norm_num at hX; exact hX x ((le_max_left _ _).trans (hLB.trans hx.1)))
    have hsub : P ⊆ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊ := by
      intro p hp'
      obtain ⟨hpr, _, hlo, hhi⟩ := hp p hp'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hpr.ne_zero).mpr hlo,
        (Nat.le_floor_iff' hpr.ne_zero).mpr hhi⟩, hpr⟩
    have hlog : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hLB)
      simpa using h
    have hlog2 : Real.log (L ^ 2) = 2 * Real.log L := by rw [Real.log_pow]; norm_num
    rw [hlog2, Real.log_mul (by norm_num) (by linarith : Real.log L ≠ 0), add_sub_cancel_right] at hpi
    have hcap : (2 * Real.log L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hlogtwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    calc
      _ ≤ ∑ p ∈ P, 2 * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp'
        exact (primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.2.trans_eq (div_eq_mul_inv ..)
      _ ≤ ∑ p ∈ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊, 2 * (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 8 := by rw [← mul_sum]; linarith
      _ ≤ _ := le_max_left _ _
  · have hsub : P ⊆ range (⌊B ^ 2⌋₊ + 1) := by
      intro p hp'
      have hp0 := (hp p hp').1.ne_zero
      have hpB : (p : ℝ) ≤ B ^ 2 := (hp p hp').2.2.2.trans
        (pow_le_pow_left₀ (zero_le_one.trans hL) (le_of_lt (lt_of_not_ge hLB)) 2)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff' hp0).mpr hpB))
    calc
      _ ≤ ∑ p ∈ P, (1 : ℝ) := sum_le_sum (fun p hp' =>
        ((primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.1).trans (by norm_num))
      _ ≤ ∑ p ∈ range (⌊B ^ 2⌋₊ + 1), (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ = (⌊B ^ 2⌋₊ + 1 : ℕ) := by simp
      _ ≤ _ := le_max_right _ _

theorem primePresieveBlock_uniform_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℕ, 2 ≤ z → ∀ j : Fin (FareyBrun.blockCount z),
      (∑ p ∈ primePresieveBlock z j, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨C, hC, h⟩ := primeSquareBlock_bound
  refine ⟨C, hC, fun z hz j => ?_⟩
  let L := FareyBrun.edge z (j.val + 1)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have he : FareyBrun.edge (z : ℝ) j.val = L ^ 2 := by
    unfold L FareyBrun.edge
    rw [← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  apply h L hL
  intro p hp
  obtain ⟨hp', hlo, hhi⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp hp').2.1, (mem_filter.mp hp').2.2, hlo, he ▸ hhi⟩

end
end Dyadic2k.RI.ForBaseTwo
end
