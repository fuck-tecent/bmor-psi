import Conjectures.Goldbach.GrhWindowsWindow

open Finset

noncomputable section

namespace KcCriticalNear

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def atClass (q a : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Nat.mod n q = Nat.mod a q then w n else 0

def errorSize (C : ℝ) (q v : ℕ) : ℝ :=
  C * Real.sqrt v * (Real.log (2 * (q : ℝ) * v)) ^ 2 +
    2 * Real.sqrt v * Real.log v

private theorem sum_translate (w : ℕ → ℝ) (u k : ℕ) :
    ∑ i ∈ range k, w (u+1+i) =
      (∑ i ∈ range (u+k+1), w i) - ∑ i ∈ range (u+1), w i := by
  rw [show u+k+1 = u+1+k by omega, sum_range_add]
  ring

private theorem prime_loss (q a u k : ℕ) (hu : 2 ≤ u) :
    |∑ i ∈ range k, (atClass q a ArithmeticFunction.vonMangoldt (u+1+i) -
      atClass q a primeLog (u+1+i))| ≤ 2 * Real.sqrt (u+k : ℕ) * Real.log (u+k : ℕ) := by
  let v := u+k
  let f := fun n : ℕ => atClass q a ArithmeticFunction.vonMangoldt n - atClass q a primeLog n
  have point (n : ℕ) : 0 ≤ f n ∧ f n ≤ (if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    dsimp [f, atClass, primeLog]
    split_ifs with h hp <;> simp_all [ArithmeticFunction.vonMangoldt_apply_prime]
  have hi : (∑ i ∈ range k, f (u+1+i)) = ∑ i ∈ Ico (u+1) (v+1), f i := by
    rw [sum_Ico_eq_sum_range, show v+1-(u+1)=k by dsimp [v]; omega]
  rw [show (∑ i ∈ range k, (atClass q a ArithmeticFunction.vonMangoldt (u+1+i) -
    atClass q a primeLog (u+1+i))) = ∑ i ∈ range k, f (u+1+i) by rfl, hi,
    abs_of_nonneg (sum_nonneg fun i _ => (point i).1)]
  calc
    _ ≤ ∑ i ∈ Ico (u+1) (v+1), (if ¬i.Prime then ArithmeticFunction.vonMangoldt i else 0) :=
      sum_le_sum fun i _ => (point i).2
    _ ≤ ∑ i ∈ Ioc 0 v, (if ¬i.Prime then ArithmeticFunction.vonMangoldt i else 0) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_Ico, mem_Ioc] at hi ⊢
        omega
      · intro i _ _
        split_ifs <;> positivity
    _ = Chebyshev.psi v - Chebyshev.theta v := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ v by dsimp [v]; omega))

theorem class_sums
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a u k : ℕ, 0 < q → a.Coprime q → 2 ≤ u →
      |(∑ i ∈ range k, atClass q a primeLog (u+1+i)) - (k : ℝ) / q.totient| ≤
        errorSize C q (u+k) := by
  obtain ⟨C, hC, hap⟩ := Conjectures.Goldbach.GrhWindowsWindow hGRH
  refine ⟨C, hC, ?_⟩
  intro q a u k hq ha hu
  have h := hap q a u (u+k) hq ha hu (by omega)
  simp only [sum_filter, Nat.cast_add, add_sub_cancel_left] at h
  change |(∑ i ∈ range (u+k+1), atClass q a ArithmeticFunction.vonMangoldt i) -
    (∑ i ∈ range (u+1), atClass q a ArithmeticFunction.vonMangoldt i) - _| ≤ _ at h
  rw [← sum_translate] at h
  have he := prime_loss q a u k hu
  rw [sum_sub_distrib, abs_sub_comm] at he
  calc
    _ ≤ |(∑ i ∈ range k, atClass q a primeLog (u+1+i)) -
        ∑ i ∈ range k, atClass q a ArithmeticFunction.vonMangoldt (u+1+i)| +
      |(∑ i ∈ range k, atClass q a ArithmeticFunction.vonMangoldt (u+1+i)) -
        (k : ℝ)/q.totient| := abs_sub_le _ _ _
    _ ≤ _ := by
      dsimp [errorSize]
      push_cast at he ⊢
      linarith only [h, he]

def variation (f : ℕ → ℂ) (k : ℕ) : ℝ :=
  ‖f (k-1)‖ + ∑ i ∈ range (k-1), ‖f (i+1)-f i‖

theorem abel (w : ℕ → ℝ) (f : ℕ → ℂ) (k : ℕ) (B : ℝ)
    (hw : ∀ j ≤ k, |∑ i ∈ range j, w i| ≤ B) :
    ‖∑ i ∈ range k, (w i : ℂ)*f i‖ ≤ B * variation f k := by
  have hb (j : ℕ) (hj : j ≤ k) : ‖∑ i ∈ range j, (w i : ℂ)‖ ≤ B := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact hw j hj
  have h := sum_range_by_parts' (fun i => (w i : ℂ)) f k
  simp only [smul_eq_mul] at h
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  unfold variation
  rw [mul_add, mul_sum, norm_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right (hb _ le_rfl) (norm_nonneg _))
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)

def classes (q : ℕ) := (range q).filter fun a => a.Coprime q

def mean (q : ℕ) (g : ℕ → ℂ) : ℂ := (∑ a ∈ classes q, g a) / (q.totient : ℂ)

def signal (u k q : ℕ) (g f : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range k, g (Nat.mod (u+1+i) q) * ((primeLog (u+1+i) : ℂ) * f i)

private theorem fibers (q n : ℕ) (hq : 0 < q) (hn : q < n) (g : ℕ → ℂ) :
    (∑ a ∈ classes q, g a * (atClass q a primeLog n : ℂ)) =
      g (Nat.mod n q) * (primeLog n : ℂ) := by
  classical
  by_cases hp : n.Prime
  · have hc : n.Coprime q := hp.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd hq h).not_gt hn
    have hc' : (Nat.mod n q).Coprime q := by
      change (Nat.mod n q).gcd q = 1
      exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hc)
    have hm : Nat.mod n q ∈ classes q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), hc'⟩
    rw [sum_eq_single_of_mem _ hm]
    · have he : Nat.mod (Nat.mod n q) q = Nat.mod n q := Nat.mod_eq_of_lt (Nat.mod_lt _ hq)
      simp only [atClass, he, ite_true]
    · intro a ha hne
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have he : Nat.mod a q = a := Nat.mod_eq_of_lt ha'
      simp only [atClass, he, ite_eq_right (Ne.symm hne), Complex.ofReal_zero, mul_zero]
  · simp [atClass, primeLog, hp]

theorem reduced_sum
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u k q : ℕ), 2 ≤ u → 0 < q → q ≤ u →
      ∀ (g f : ℕ → ℂ), (∀ a ∈ classes q, ‖g a‖ ≤ 1) →
      ‖signal u k q g f - mean q g * (∑ i ∈ range k, f i)‖ ≤
        (q : ℝ) * errorSize C q (u+k) * variation f k := by
  classical
  obtain ⟨C, hC, hap⟩ := class_sums hGRH
  refine ⟨C, hC, ?_⟩
  intro u k q hu hq hqu g f hg
  let B := errorSize C q (u+k)
  have hB : ∀ j ≤ k, errorSize C q (u+j) ≤ B := by
    intro j hj
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (2 : ℝ) ≤ u+j := by exact_mod_cast (show 2 ≤ u+j by omega)
    have h3 : (u+j : ℝ) ≤ u+k := by exact_mod_cast Nat.add_le_add_left hj u
    dsimp [B, errorSize]
    push_cast
    gcongr
    all_goals exact Real.log_nonneg (by nlinarith)
  have hB0 : 0 ≤ B := by
    have := (hap q 1 u 0 hq (Nat.coprime_one_left _) hu).trans (hB 0 (Nat.zero_le _))
    exact (abs_nonneg _).trans this
  have hv : 0 ≤ variation f k := by unfold variation; positivity
  let φ : ℝ := q.totient
  let w := fun a i => atClass q a primeLog (u+1+i) - 1/φ
  have hw (a : ℕ) (ha : a ∈ classes q) (j : ℕ) (hj : j ≤ k) :
      |∑ i ∈ range j, w a i| ≤ B := by
    simp only [w, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
    exact (hap q a u j hq (mem_filter.mp ha).2 hu).trans (hB j hj)
  have heq : signal u k q g f - mean q g * (∑ i ∈ range k, f i) =
      ∑ a ∈ classes q, g a * (∑ i ∈ range k, (w a i : ℂ) * f i) := by
    unfold signal mean
    simp_rw [w, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, sub_mul, sum_sub_distrib,
      mul_sub, sum_sub_distrib]
    congr 1
    · simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc, ← fibers q (u+1+i) hq (by omega) g, sum_mul]
      apply sum_congr rfl
      intro a _
      ring
    · simp only [← mul_sum, φ, Complex.ofReal_natCast]
      rw [← sum_mul]
      ring
  rw [heq]
  calc
    _ ≤ ∑ a ∈ classes q, ‖g a * (∑ i ∈ range k, (w a i : ℂ) * f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ classes q, B * variation f k := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      exact (mul_le_mul (hg a ha) (abel (w a) f k B (hw a ha)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      change ((classes q).card : ℝ) * (B * variation f k) ≤ (q : ℝ) * B * variation f k
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB0 hv)
      exact_mod_cast (card_filter_le _ _).trans (card_range q).le

end KcCriticalNear
