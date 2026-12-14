import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

private lemma gcdFiberSum (H q n : ℕ) (hq : 0 < q) (hn : 0 < n) (hnq : n ∣ q) :
    (∑ i ∈ n.divisors, ((Icc 1 H).filter (fun r => q / q.gcd r = i)).card) =
      H / (q / n) := by
  rw [sum_card_fiberwise_eq_card_filter (Icc 1 H) n.divisors (fun r => q / q.gcd r),
    ← Nat.Ioc_filter_dvd_card_eq_div]
  have hi : Icc 1 H = Ioc 0 H := by
    ext r
    simp only [mem_Icc, mem_Ioc, Nat.lt_iff_add_one_le]
  rw [hi]
  apply congrArg Finset.card
  apply filter_congr
  intro r _
  have hd := Nat.div_dvd_of_dvd hnq
  have he := Nat.div_dvd_div_iff_left hq (Nat.gcd_dvd_left q r) hd
  rw [Nat.div_div_self hnq hq.ne'] at he
  rw [Nat.mem_divisors, and_iff_left hn.ne', he, Nat.dvd_gcd_iff, and_iff_right hd]

private lemma gcdFloorBound (H q n : ℕ) (hq : 0 < q) (hn : 0 < n) (hnq : n ∣ q) :
    |((H / (q / n) : ℕ) : ℝ) - (H : ℝ) * ((n : ℝ) / q)| ≤ 1 := by
  have hk := Nat.div_pos (Nat.le_of_dvd hq hnq) hn
  have he : (H : ℝ) * ((n : ℝ) / q) = (H : ℝ) / ((q / n : ℕ) : ℝ) := by
    rw [Nat.cast_div hnq (by positivity : (n : ℝ) ≠ 0), div_div_eq_mul_div, mul_div_assoc]
  rw [he, abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
  have hu : (H : ℝ) / ((q / n : ℕ) : ℝ) < ((H / (q / n) : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hk : (0 : ℝ) < ((q / n : ℕ) : ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ H hk
  linarith

private lemma gcdFiberBound (H q d : ℕ) (hq : 0 < q) (hd : d ∈ q.divisors) :
    |(((Icc 1 H).filter (fun r => q.gcd r = d)).card : ℝ) -
      (H : ℝ) * (((q / d).totient : ℝ) / q)| ≤ ((q / d).divisors.card : ℝ) := by
  let f := fun i : ℕ => (((Icc 1 H).filter (fun r => q / q.gcd r = i)).card : ℝ) -
    (H : ℝ) * ((i.totient : ℝ) / q)
  let g := fun n : ℕ => ((H / (q / n) : ℕ) : ℝ) - (H : ℝ) * ((n : ℝ) / q)
  have hsum : ∀ n > 0, n ∣ q → (∑ i ∈ n.divisors, f i) = g n := by
    intro n hn hnq
    dsimp only [f, g]
    rw [sum_sub_distrib, ← Nat.cast_sum, gcdFiberSum H q n hq hn hnq,
      ← mul_sum, ← sum_div, ← Nat.cast_sum, Nat.sum_totient]
  have hdq := Nat.dvd_of_mem_divisors hd
  have hn := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_mem_divisors hd)
  have hnq := Nat.div_dvd_of_dvd hdq
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := f) (g := g) {n | n ∣ q} (fun _ _ h₁ h₂ => dvd_trans h₁ h₂)).mp hsum
    (q / d) hn hnq
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℝ) * g y)] at hinv
  have hf : (Icc 1 H).filter (fun r => q.gcd r = d) =
      (Icc 1 H).filter (fun r => q / q.gcd r = q / d) := by
    apply filter_congr
    intro r _
    constructor
    · intro h
      rw [h]
    · intro h
      have hh := congrArg (fun i => q / i) h
      change q / (q / q.gcd r) = q / (q / d) at hh
      rwa [Nat.div_div_self (Nat.gcd_dvd_left q r) hq.ne', Nat.div_div_self hdq hq.ne'] at hh
  rw [hf]
  change |f (q / d)| ≤ _
  rw [← hinv]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ (q / d).divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hm : |(μ (q / d / i) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / d / i))
      have hg : |g i| ≤ 1 := gcdFloorBound H q i hq (Nat.pos_of_mem_divisors hi)
        (dvd_trans (Nat.dvd_of_mem_divisors hi) hnq)
      rw [abs_mul]
      exact (mul_le_mul hm hg (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem Conjectures.Erdos.SmoothTriplesGcdTailDegree : (by
  classical
  exact ∀ (H q D : ℕ), 0 < H → 0 < q →
    let ds := q.divisors.filter (fun d => D < d)
    let degree := ((Finset.Icc 1 H).filter (fun r => D < q.gcd r)).card
    let main := ds.sum (fun d => ((q / d).totient : ℝ) / (q : ℝ))
    let rounding := ds.sum (fun d => ((q / d).divisors.card : ℝ))
    |(degree : ℝ) / (H : ℝ) - main| ≤ rounding / (H : ℝ)) := by
  classical
  intro H q D hH hq ds degree main rounding
  have hcount : degree = ∑ d ∈ ds, ((Icc 1 H).filter (fun r => q.gcd r = d)).card := by
    rw [sum_card_fiberwise_eq_card_filter (Icc 1 H) ds (fun r => q.gcd r)]
    apply congrArg Finset.card
    apply filter_congr
    intro r _
    have hm : q.gcd r ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hq.ne'⟩
    simp only [ds, mem_filter, hm, true_and]
  have hbound : |(degree : ℝ) - (H : ℝ) * main| ≤ rounding := by
    rw [hcount, Nat.cast_sum]
    unfold main rounding
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    exact gcdFiberBound H q d hq (mem_filter.mp hd).1
  have hpos : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    _ = |(degree : ℝ) - (H : ℝ) * main| / (H : ℝ) := by
      have he := abs_div ((degree : ℝ) - (H : ℝ) * main) (H : ℝ)
      rw [sub_div, mul_div_cancel_left₀ _ hpos.ne', abs_of_pos hpos] at he
      exact he
    _ ≤ _ := div_le_div_of_nonneg_right hbound hpos.le
