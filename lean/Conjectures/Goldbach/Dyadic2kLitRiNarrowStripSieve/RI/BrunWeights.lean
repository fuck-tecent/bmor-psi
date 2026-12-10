import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunBlocks
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserPointwise

namespace Dyadic2k.RI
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
end Dyadic2k.RI
