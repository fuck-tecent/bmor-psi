import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem residuePair_density (p d : ℕ) [NeZero p] :
    (uniformZModLaw p).probability (fun x => x = 0 ∨ x + (d : ZMod p) = 0) =
      (2 - (if p ∣ d then 1 else 0)) / (p : ℝ) := by
  have he : (fun x : ZMod p => x = 0 ∨ x + (d : ZMod p) = 0) =
      fun x => x ∈ ({0, -(d : ZMod p)} : Finset (ZMod p)) := by
    funext x
    simp only [mem_insert, mem_singleton, add_eq_zero_iff_eq_neg]
  rw [he]
  have hcount : (({0, -(d : ZMod p)} : Finset (ZMod p)).card : ℝ) =
      2 - if p ∣ d then 1 else 0 := by
    by_cases hd : p ∣ d
    · have hzero := (ZMod.natCast_eq_zero_iff d p).mpr hd
      norm_num [hd, hzero]
    · have hne : 0 ≠ -(d : ZMod p) := by simpa [eq_comm, ZMod.natCast_eq_zero_iff] using hd
      rw [card_pair hne]
      simp [hd]
  unfold FiniteLaw.probability FiniteLaw.average
  simp only [uniformZModLaw, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul]
  rw [hcount]
  ring

private theorem divisor_reciprocal_le {P : Finset ℕ} {a : ℝ} (ha : 0 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ a ≤ (p : ℝ)) (d : ℕ) (hd : 0 < d) :
    (∑ p ∈ P.filter (fun p => p ∣ d), 1 / (p : ℝ)) ≤ Real.log (d : ℝ) / (a * Real.log 2) := by
  let U := P.filter (fun p => p ∣ d)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : U ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpP, hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1, hpd, hd.ne'⟩
  have hprod : (∏ p ∈ U, p) ∣ d :=
    (prod_dvd_prod_of_subset U d.primeFactors (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd d)
  have hcard : 2 ^ U.card ≤ d := by
    calc
      _ = ∏ _p ∈ U, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ U, p := prod_le_prod (fun p hp => (hP p (mem_filter.mp hp).1).1.two_le)
      _ ≤ _ := Nat.le_of_dvd hd hprod
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ U.card)
    (show (2 : ℝ) ^ U.card ≤ d by exact_mod_cast hcard)
  rw [Real.log_pow] at hlog
  calc
    _ ≤ ∑ _p ∈ U, 1 / a := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le ha (hP p (mem_filter.mp hp).1).2
    _ = (U.card : ℝ) / a := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ ha (mul_pos ha h₂)).mpr
      have hh := mul_le_mul_of_nonneg_left hlog ha.le
      nlinarith only [hh]

theorem prime_pair_avoidance_probability (P : Finset ℕ) (a Y : ℝ) (ha : 0 < a)
    (hY : 0 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y)
    (A N d r : ℕ) [NeZero N] (hd : 0 < d) :
    (uniformFiniteLaw (Fin N)).probability
      (fun j => mrtPrimeAvoids P (A + j.val) ∧ mrtPrimeAvoids P (A + j.val + d)) ≤
      Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ)) + Real.log (d : ℝ) / (a * Real.log 2)) +
        Real.exp (4 * ∑ p ∈ P, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).1.ne_zero⟩
  let E := fun (p : P) (x : ZMod (p : ℕ)) => x = 0 ∨ x + (d : ZMod (p : ℕ)) = 0
  let μ := fun p : P => (uniformZModLaw (p : ℕ)).probability (E p)
  have hμ (p : P) : μ p = (2 - (if (p : ℕ) ∣ d then 1 else 0)) / (p : ℝ) :=
    residuePair_density p d
  have hμbounds (p : P) : 0 ≤ μ p ∧ μ p ≤ 1 := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (hP p p.property).1.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    rw [hμ]
    split_ifs <;> constructor
    all_goals first | positivity | exact (div_le_one hp0).mpr (by linarith)
  have hsieve := finite_interval_sieve (fun p : P => (p : ℕ))
    (primeSet_pairwise_coprime P (fun p hp => (hP p hp).1))
    A N E r Y hY (fun p => (hP p p.property).2.2)
  have he : avoidsEvents univ
      (fun p : P => fun j : Fin N => E p ((A + j.val : ℕ) : ZMod (p : ℕ))) =
      fun j => mrtPrimeAvoids P (A + j.val) ∧ mrtPrimeAvoids P (A + j.val + d) := by
    funext j
    apply propext
    simp only [avoidsEvents, mem_univ, forall_true_left, E, not_or, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff, mrtPrimeAvoids, Subtype.forall, forall_and]
  rw [he, Fintype.card_coe] at hsieve
  change _ ≤ (∏ p : P, (1 - μ p)) + elementarySymmetric univ μ (2 * r + 1) + _ at hsieve
  have hsum : (∑ p : P, μ p) = 2 * (∑ p ∈ P, 1 / (p : ℝ)) -
      ∑ p ∈ P.filter (fun p => p ∣ d), 1 / (p : ℝ) := by
    have hh (p : P) : μ p = 2 * (1 / (p : ℝ)) -
        if (p : ℕ) ∣ d then (1 / (p : ℝ)) else 0 := by rw [hμ]; split_ifs <;> ring
    simp_rw [hh, sum_sub_distrib, ← mul_sum]
    have h₁ : (∑ p ∈ P, 1 / (p : ℝ)) = ∑ p : P, 1 / (p : ℝ) :=
      sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl) (fun p => 1 / (p : ℝ))
    have h₂ : (∑ p ∈ P, if p ∣ d then 1 / (p : ℝ) else 0) =
        ∑ p : P, if (p : ℕ) ∣ d then 1 / (p : ℝ) else 0 :=
      sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => if p ∣ d then 1 / (p : ℝ) else 0)
    simp only [h₁, ← h₂, ← sum_filter]
  have hmain := one_sub_product_le_exp μ (fun p => (hμbounds p).2)
  have htail := elementarySymmetric_exp_bound (univ : Finset P)
    μ (fun p _ => (hμbounds p).1) (2 * r + 1) 2 (by norm_num)
  rw [hsum] at hmain htail
  apply hsieve.trans
  apply add_le_add _ le_rfl
  apply add_le_add
  · have hb := divisor_reciprocal_le ha (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) d hd
    exact hmain.trans (Real.exp_le_exp.mpr (by linarith))
  · apply htail.trans
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr _) (by positivity)
    have hh : 0 ≤ ∑ p ∈ P.filter (fun p => p ∣ d), 1 / (p : ℝ) :=
      sum_nonneg (fun _ _ => by positivity)
    linarith

end

end MrtShortVariance
