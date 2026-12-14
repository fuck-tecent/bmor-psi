import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerGood

/-! An exponential moment of the large-prime divisor sum, uniformly over the
length of the initial interval. -/
noncomputable section
namespace ShortAP.EulerMoment
open Finset

private theorem subset_event {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℝ) (n : ℕ) :
    (∏ p ∈ S, if p ∣ n+1 then a p else 0) =
      if (∏ p ∈ S, p) ∣ n+1 then (∏ p ∈ S, a p) else 0 := by
  split
  next hd =>
    refine prod_congr rfl fun p hp => ite_eq_left ?_
    exact (dvd_prod_of_mem (fun p => p) hp).trans hd
  next hd =>
    have h : ¬ ∀ p ∈ S, p ∣ n+1 := by
      intro h
      have hs : S ⊆ (n+1).primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨hS p hp, h p hp, Nat.succ_ne_zero _⟩
      exact hd ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
        (Nat.prod_primeFactors_dvd _))
    push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (ite_eq_right hn)

private theorem mean_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a : ℕ → ℝ} (ha : ∀ p ∈ P, 0 ≤ a p) (Y : ℕ) :
    (∑ n ∈ range Y, ∏ p ∈ P, (1 + if p ∣ n+1 then a p else 0)) ≤
      (Y:ℝ) * ∏ p ∈ P, (1 + a p / p) := by
  simp_rw [prod_one_add]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs := mem_powerset.mp hS
  have hp : ∀ p ∈ S, p.Prime := fun p h => hP p (hs h)
  simp_rw [subset_event hp]
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, prod_div_distrib,
    ← prod_natCast S (fun p => p)]
  apply (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (prod_nonneg (fun p h => ha p (hs h)))).trans
  exact le_of_eq (by ring)

private theorem exp_sub {x B : ℝ} (hx : 0 ≤ x) (h : x ≤ B) :
    Real.exp x - 1 ≤ Real.exp B * x := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hx]

private theorem local_exp {T B : ℝ} {d p : ℕ} (hd : 0 < d) (hp : d < p)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (ht : T ≤ B*d) :
    1 + (Real.exp (T / ((p:ℝ)-1)) - 1) / (p:ℝ) ≤
      Real.exp ((Real.exp B * T) * (1 / ((p:ℝ)-1)^2)) := by
  have h1 : (d:ℝ) ≤ (p:ℝ) - 1 := by
    have hdp : (d:ℝ) + 1 ≤ p := by exact_mod_cast hp
    linarith
  have h2 : 0 < (p:ℝ) - 1 := lt_of_lt_of_le (by positivity) h1
  have h3 : 0 < (p:ℝ) := by linarith
  have hx : T / ((p:ℝ)-1) ≤ B := (div_le_iff₀ h2).mpr
    (ht.trans (mul_le_mul_of_nonneg_left h1 hB))
  rw [add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  calc
    _ ≤ Real.exp B * (T / ((p:ℝ)-1)) / (p:ℝ) :=
      div_le_div_of_nonneg_right (exp_sub (by positivity) hx) h3.le
    _ ≤ Real.exp B * (T / ((p:ℝ)-1)) / ((p:ℝ)-1) :=
      div_le_div_of_nonneg_left (by positivity) h2 (by linarith)
    _ = _ := by field_simp

def mass (d Y n : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE Y).filter (d < ·) with p ∣ n, 1 / ((p:ℝ)-1)

theorem moment {T B : ℝ} {d : ℕ} (hd : 0 < d) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (ht : T ≤ B*d) (Y : ℕ) :
    (∑ n ∈ range Y, Real.exp (T * mass d Y (n+1))) ≤
      Y * Real.exp (2 * Real.exp B * B) := by
  let P := (Nat.primesLE Y).filter (d < ·)
  let a := fun p : ℕ => Real.exp (T / ((p:ℝ)-1)) - 1
  have hp : ∀ p ∈ P, p.Prime := fun _ hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have ha : ∀ p ∈ P, 0 ≤ a p := by
    intro p h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have h1 : 0 < (p:ℝ) - 1 := by linarith
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have he : ∀ n : ℕ, Real.exp (T * mass d Y (n+1)) =
      ∏ p ∈ P, (1 + if p ∣ n+1 then a p else 0) := by
    intro n
    unfold mass
    rw [sum_filter (fun p => p ∣ n+1), mul_sum, Real.exp_sum]
    refine prod_congr rfl fun p _ => ?_
    unfold a
    split <;> simp [div_eq_mul_inv]
  simp_rw [he]
  apply (mean_prod hp ha Y).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Y)
  have hbound : Real.exp B * T * (∑ p ∈ P, 1 / ((p:ℝ)-1)^2) ≤ 2 * Real.exp B * B := by
    apply (mul_le_mul_of_nonneg_left (FixedCluster.euler_square_tail hd Y)
      (show 0 ≤ Real.exp B * T by positivity)).trans
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    calc
      _ ≤ Real.exp B * (B*d) * (2 / (d:ℝ)) := by gcongr
      _ = _ := by field_simp
  apply le_trans _ (Real.exp_le_exp.mpr hbound)
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun p h => by have := ha p h; positivity)
    (fun _ h => local_exp hd (mem_filter.mp h).2 hT hB ht)

end ShortAP.EulerMoment
