import Mathlib

open Finset ArithmeticFunction

namespace StadlmannGaps

noncomputable section

def blank (n h : ℕ) : ℝ := by
  classical
  exact if ∀ m ∈ Ioc n (n + h), ¬m.Prime then 1 else 0

def weight (n : ℕ) : ℝ := 1 + ∑ h ∈ Icc 1 (n / 200), blank n h

lemma blank_nonneg (n h : ℕ) : 0 ≤ blank n h := by
  unfold blank
  split <;> norm_num

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  exact add_nonneg zero_le_one (sum_nonneg fun _ _ => blank_nonneg _ _)

lemma window_lower {p q : ℕ} (hpq : p < q)
    (hgap : ∀ m ∈ Ioc p (q - 1), ¬m.Prime) :
    ((q - p : ℕ) : ℝ) ^ 2 ≤ 4000 * ∑ n ∈ Ico p q, weight n := by
  let width := q - p
  let left := p + width / 2
  let block := Icc left (left + width / 4)
  have sub : block ⊆ Ico p q := by
    intro n hn
    have := mem_Icc.mp hn
    apply mem_Ico.mpr
    dsimp [left, width] at *
    omega
  have lower (n) (hn : n ∈ block) : (width : ℝ) / 1000 ≤ weight n := by
    have hr := mem_Icc.mp hn
    have hs : Icc 1 (width / 1000) ⊆ Icc 1 (n / 200) := by
      apply Icc_subset_Icc le_rfl
      dsimp [left] at hr
      omega
    have he (h) (hh : h ∈ Icc 1 (width / 1000)) : blank n h = 1 := by
      unfold blank
      apply ite_eq_left
      intro m hm
      apply hgap m
      have := mem_Icc.mp hh
      have hmn := mem_Ioc.mp hm
      apply mem_Ioc.mpr
      dsimp [left, width] at hr
      dsimp [width] at this
      omega
    unfold weight
    refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs
      (fun h _ _ => blank_nonneg n h)))
    rw [sum_congr rfl he, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have ht : (width : ℝ) ≤ 1000 * ((↑(width / 1000 + 1 - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show width ≤ 1000 * (width / 1000 + 1 - 1 + 1) by omega)
    linarith
  have hc : (width : ℝ) ≤ 4 * (block.card : ℝ) := by
    exact_mod_cast (show width ≤ 4 * block.card by unfold block; rw [Nat.card_Icc]; omega)
  calc
    _ = (width : ℝ) ^ 2 := rfl
    _ ≤ 4000 * ∑ _n ∈ block, (width : ℝ) / 1000 := by
      rw [sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) width)]
    _ ≤ 4000 * ∑ n ∈ block, weight n :=
      mul_le_mul_of_nonneg_left (sum_le_sum lower) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun n _ _ => weight_nonneg n)) (by norm_num)

def nextPrimes (N p : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Icc (p + 1) (2 * N)).filter
    (fun q => q.Prime ∧ ∀ m ∈ Ioc p (q - 1), ¬m.Prime)

theorem gaps_le_windows (N : ℕ) :
    ∑ p ∈ (Icc 2 N).filter Nat.Prime, ∑ q ∈ nextPrimes N p, ((q - p : ℕ) : ℝ) ^ 2 ≤
      4000 * ∑ n ∈ range (2 * N), weight n := by
  classical
  let pairs := ((Icc 2 N).filter Nat.Prime).sigma (nextPrimes N)
  let cell := fun pair : Σ _ : ℕ, ℕ => Ico pair.1 pair.2
  have info (pair) (hp : pair ∈ pairs) : pair.1.Prime ∧ pair.1 < pair.2 ∧
      pair.2 ≤ 2 * N ∧ pair.2.Prime ∧ ∀ m ∈ Ioc pair.1 (pair.2 - 1), ¬m.Prime := by
    obtain ⟨ha, hb⟩ := mem_sigma.mp hp
    simp only [nextPrimes, mem_filter, mem_Icc] at hb
    exact ⟨(mem_filter.mp ha).2, hb.1.1, hb.1.2, hb.2⟩
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Σ _ : ℕ, ℕ)) cell := by
    intro pair hp other ho hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨ha, hab, _, hb, hbetween⟩ := info pair hp
    obtain ⟨hc, hcd, _, hd, hother⟩ := info other ho
    have hna := mem_Ico.mp hn
    have hnc := mem_Ico.mp hm
    have he : pair.1 = other.1 := by
      rcases lt_trichotomy pair.1 other.1 with hlt|he|hgt
      · exact (hbetween _ (mem_Ioc.mpr ⟨hlt, by omega⟩) hc).elim
      · exact he
      · exact (hother _ (mem_Ioc.mpr ⟨hgt, by omega⟩) ha).elim
    have he' : pair.2 = other.2 := by
      rcases lt_trichotomy pair.2 other.2 with hlt|he'|hgt
      · exact (hother _ (mem_Ioc.mpr ⟨by omega, by omega⟩) hb).elim
      · exact he'
      · exact (hbetween _ (mem_Ioc.mpr ⟨by omega, by omega⟩) hd).elim
    exact hne (Sigma.ext he (heq_of_eq he'))
  have hsub : pairs.biUnion cell ⊆ range (2 * N) := by
    intro n hn
    obtain ⟨pair, hp, hm⟩ := mem_biUnion.mp hn
    exact mem_range.mpr ((mem_Ico.mp hm).2.trans_le (info pair hp).2.2.1)
  rw [sum_sigma']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => weight_nonneg n)) (by norm_num : (0 : ℝ) ≤ 4000))
  rw [sum_biUnion hdisj, mul_sum]
  apply sum_le_sum
  intro pair hp
  exact window_lower (info pair hp).2.1 (info pair hp).2.2.2.2

def extra (m : ℕ) : ℝ := if m.Prime then 0 else vonMangoldt m

lemma extra_nonneg (m : ℕ) : 0 ≤ extra m := by
  unfold extra
  split
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma extra_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Icc 0 N, extra m ≤ 2 * Real.sqrt N * Real.log N := by
  have ht := Chebyshev.psi_sub_theta_le (x := N) (by exact_mod_cast hN)
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    sum_filter, ← sum_sub_distrib] at ht
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
  intro m _
  by_cases hm : m.Prime
  · simp [extra, hm, vonMangoldt_apply_prime hm]
  · simp [extra, hm]

def windowMass (n h : ℕ) := ∑ m ∈ Ioc n (n + h), extra m

lemma extra_square {X h : ℕ} (hX : 1 ≤ X) (hh : h ≤ X) :
    ∑ n ∈ Icc X (2 * X), (windowMass n h) ^ 2 ≤
      16 * (h : ℝ) * X * Real.log (4 * (X : ℝ)) ^ 2 := by
  let total := ∑ m ∈ Icc 0 (4 * X), extra m
  have ht : 0 ≤ total := sum_nonneg fun _ _ => extra_nonneg _
  have hle (n) (hn : n ∈ Icc X (2 * X)) : windowMass n h ≤ total := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => extra_nonneg m)
    intro m hm
    have := mem_Ioc.mp hm
    have := (mem_Icc.mp hn).2
    apply mem_Icc.mpr
    omega
  have mass : ∑ n ∈ Icc X (2 * X), windowMass n h ≤ (h : ℝ) * total := by
    have row (n : ℕ) : windowMass n h = ∑ j ∈ Icc 1 h, extra (n + j) := by
      symm
      apply sum_bij' (fun j _ => n + j) (fun m _ => m - n) <;>
        intros <;> simp_all only [mem_Icc, mem_Ioc] <;> omega
    simp_rw [row]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j ∈ Icc 1 h, total := by
        apply sum_le_sum
        intro j hj
        rw [← sum_image (f := extra) (g := fun n => n + j)
          (show Set.InjOn (fun n : ℕ => n + j) (↑(Icc X (2 * X))) from
            fun _ _ _ _ he => Nat.add_right_cancel he)]
        apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => extra_nonneg m)
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have := (mem_Icc.mp hn).2
        have := (mem_Icc.mp hj).2
        apply mem_Icc.mpr
        omega
      _ = _ := by simp [Nat.card_Icc]
  have htot := extra_sum (N := 4 * X) (by omega)
  push_cast at htot
  calc
    _ ≤ ∑ n ∈ Icc X (2 * X), windowMass n h * total := by
      apply sum_le_sum
      intro n hn
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hle n hn) (sum_nonneg fun m _ => extra_nonneg m)
    _ ≤ (h : ℝ) * total ^ 2 := by
      rw [← sum_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right mass ht
    _ ≤ (h : ℝ) * (2 * Real.sqrt (4 * X) * Real.log (4 * X)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

end

end StadlmannGaps
