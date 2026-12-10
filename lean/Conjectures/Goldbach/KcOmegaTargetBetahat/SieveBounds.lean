import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.TotientAndOcc
import Conjectures.Goldbach.KcOmegaTwoLinearSieve

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 4. Two-linear-sieve upper bounds (`piJ_upper_le_seven` and `piJ_upper_bad`) -/

theorem two_linear_sieve_nat (τ : ℝ) (hτ : 0 < τ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ N d : ℕ, Even N → 1 ≤ d → Nat.Coprime d N →
      X0 ≤ (N : ℝ) / (d : ℝ) →
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        (4 + τ) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 := by
  obtain ⟨X1, hSieve⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve τ hτ
  refine ⟨max X1 2, le_max_right _ _, fun N d hev hd1 hcop hXd => ?_⟩
  have hX1 : X1 ≤ (N : ℝ) / (d : ℝ) := (le_max_left _ _).trans hXd
  have hX2 : (2 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_max_right _ _).trans hXd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
    have := (le_div_iff₀ hd_pos).mp hX2
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN_ge2
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcopZ : Nat.Coprime d (Int.natAbs (N : ℤ)) := by simpa [Int.natAbs_natCast] using hcop
  have hevZ : Even ((N : ℤ) * (d : ℤ)) := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨(k : ℤ) * (d : ℤ), by push_cast [hk]; ring⟩
  have hbd := hSieve ((N : ℝ) / (d : ℝ)) hX1 d (N : ℤ) (-1 : ℤ) hd1 hN0 hcopZ hevZ (Or.inr rfl)
  -- Injection `p ↦ (N - p) / d` into the sieve set
  have hcard : ((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card ≤
      ((Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * (d : ℤ) * (q : ℤ))))).card := by
    refine Finset.card_le_card_of_injOn (fun p => (N - p) / d) ?_ ?_
    · intro p hp
      obtain ⟨hpR, hpr, hdvd, hqp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hpN : p < N := Finset.mem_range.mp hpR
      have hqle : ((N - p) / d : ℕ) ≤ Nat.floor ((N : ℝ) / (d : ℝ)) := by
        refine Nat.le_floor ?_
        calc (((N - p) / d : ℕ) : ℝ) ≤ ((N - p : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
          _ ≤ (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N p) hd_pos.le
      have hback : Int.toNat ((N : ℤ) + (-1 : ℤ) * (d : ℤ) * (((N - p) / d : ℕ) : ℤ)) = p := by
        have hmul : d * ((N - p) / d) = N - p := Nat.mul_div_cancel' hdvd
        have h1 : (N : ℤ) + (-1 : ℤ) * (d : ℤ) * (((N - p) / d : ℕ) : ℤ) = (p : ℤ) := by
          have hmulZ : (d : ℤ) * (((N - p) / d : ℕ) : ℤ) = (N : ℤ) - (p : ℤ) := by
            have := congrArg (fun n : ℕ => (n : ℤ)) hmul
            rw [Nat.cast_mul, Nat.cast_sub hpN.le] at this; exact this
          linarith
        rw [h1, Int.toNat_natCast]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqle), hqp, ?_⟩)
      dsimp only; rwa [hback]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      have hp₁N := Finset.mem_range.mp h1.1; have hp₂N := Finset.mem_range.mp h2.1
      dsimp only at heq
      have heq' : N - p₁ = N - p₂ := by rw [← Nat.mul_div_cancel' h1.2.2.1, ← Nat.mul_div_cancel' h2.2.2.1, heq]
      omega
  have hcast : (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      (((Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * (d : ℤ) * (q : ℤ))))).card : ℝ) := by
    exact_mod_cast hcard
  refine hcast.trans (hbd.trans_eq ?_)
  simp only [Int.natAbs_natCast]; rfl

private theorem list_prod_le_pow (l : List ℕ) (q : ℕ) (hq : ∀ x ∈ l, x ≤ q) :
    l.prod ≤ q ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hq a (by simp)) (ih fun x hx => hq x (by simp [hx]))

theorem cardFactors_eq_length (n : ℕ) :
    ArithmeticFunction.cardFactors n = n.primeFactorsList.length := by
  simp [ArithmeticFunction.cardFactors_apply]

theorem rho_le_two_pow_cardFactors (d : ℕ) :
    rho d ≤ (2 : ℝ) ^ (ArithmeticFunction.cardFactors d) := by
  unfold rho
  have hle : ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (2 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun p hp => by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
      exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [Finset.prod_const] at hle
  refine hle.trans (pow_le_pow_right₀ (by norm_num) ?_)
  calc (d.primeFactors.filter (fun p => 2 < p)).card
      ≤ d.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ d.primeFactorsList.length := by
        rw [Nat.primeFactors]; exact List.toFinset_card_le _
    _ = ArithmeticFunction.cardFactors d := (cardFactors_eq_length d).symm

private theorem sum_inv_cardFactors_le (N : ℕ) : ∀ s : ℕ,
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s := by
  intro s; induction s with
  | zero =>
    rw [pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = 0) ⊆ {1} := fun d hd => by
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      have hd1 := (Finset.mem_Icc.mp hdI).1
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      rw [cardFactors_eq_length] at hcf
      have hmem : p ∈ d.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
      have hpos : 0 < d.primeFactorsList.length := List.length_pos_of_mem hmem
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by simp)
  | succ s ih =>
    let Ps := (Finset.Icc 1 N).filter Nat.Prime
    let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s)
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1) ⊆
        (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      intro d hd
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      have hdne1 : d ≠ 1 := fun h => by subst h; simp at hcf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne1
      refine Finset.mem_image.mpr ⟨(p, d / p), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hpd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hdN⟩, hp⟩
      · have hdp_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hcf_mul : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / p) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpd]
          exact ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega)
        rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
        have hcf_dp : ArithmeticFunction.cardFactors (d / p) = s := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self d p).trans hdN⟩, hcf_dp⟩
    calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1), (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product]
          have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * m : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
            intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
      _ ≤ (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s + 1) := (pow_succ' _ s).symm

theorem sum_inv_cardFactors_with_prime_le (N s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1 ∧ ∃ p ∈ P, p ∣ d), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s := by
  let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s)
  have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1 ∧ ∃ p ∈ P, p ∣ d) ⊆
      (P ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2) := by
    intro d hd
    obtain ⟨hdI, hcf, p, hpP, hpd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    have hp := hP p hpP
    have hdp_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hcf_mul : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpd]
      exact ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega)
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
    have hcf_dp : ArithmeticFunction.cardFactors (d / p) = s := by omega
    exact Finset.mem_image.mpr ⟨(p, d / p), Finset.mem_product.mpr ⟨hpP,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self d p).trans hdN⟩, hcf_dp⟩⟩, Nat.mul_div_cancel' hpd⟩
  calc _ ≤ ∑ d ∈ (P ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ P ×ˢ Ms, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
    _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ p ∈ P, ∑ m ∈ Ms, (1 : ℝ) / ((p * m : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
          intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left (sum_inv_cardFactors_le N s) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem sum_inv_cardFactors_nonsqf_le (N s : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d), (1 : ℝ) / (d : ℝ) ≤
      2 * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (s - 2) := by
  let Ps := (Finset.Icc 1 N).filter Nat.Prime
  let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s - 2)
  have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d) ⊆
      (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2) := by
    intro d hd
    obtain ⟨hdI, hcf, hnsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
    obtain ⟨p, hp, hppd⟩ := hnsq
    have hpp_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have hdp_pos : 1 ≤ d / (p * p) := Nat.div_pos (Nat.le_of_dvd (by omega) hppd) hpp_pos
    have hcf_mul : ArithmeticFunction.cardFactors d =
        ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / (p * p)) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hppd]
      rw [ArithmeticFunction.cardFactors_mul hpp_pos.ne' (by omega), ArithmeticFunction.cardFactors_mul hp.ne_zero hp.ne_zero]
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
    have hcf_dp : ArithmeticFunction.cardFactors (d / (p * p)) = s - 2 := by omega
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) ((dvd_mul_right p p).trans hppd)).trans hdN
    exact Finset.mem_image.mpr ⟨(p, d / (p * p)), Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self _ _).trans hdN⟩, hcf_dp⟩⟩,
      Nat.mul_div_cancel' hppd⟩
  calc _ ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
    _ = (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) * (p : ℝ))) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * p * m : ℕ) : ℝ) =
            ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
          intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    _ ≤ 2 * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s - 2) :=
        mul_le_mul (sum_inv_sq_primes_le_two Ps fun p hp => (Finset.mem_filter.mp hp).2)
          (sum_inv_cardFactors_le N (s - 2)) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

/-- Decomposition of primes `p < N` with `cardFactors (N - p) = r + 1` via the largest prime factor `q ∣ N - p`. -/
theorem split_by_maxPrime_card {N r : ℕ} (hN : 10 ≤ N) (hr : 1 ≤ r)
    (P_p : ℕ → Prop) [DecidablePred P_p] (D : Finset ℕ)
    (hcover : ∀ p : ℕ, p < N → p.Prime → ¬ p ∣ N → (N : ℝ) / (Real.log (N : ℝ)) ^ 3 < ((N - p : ℕ) : ℝ) →
      ArithmeticFunction.cardFactors (N - p) = r + 1 → P_p p →
      ∃ q : ℕ, q.Prime ∧ q ∣ N - p ∧ (N - p) / q ∈ D ∧ (N - p : ℕ) ≤ q ^ (r + 1)) :
    (((Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧ P_p p)).card : ℝ) ≤
      2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) +
        ∑ d ∈ D, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) := by
  set S := (Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧ P_p p)
  set S1 := S.filter (fun p => p ∣ N)
  set S2 := S.filter (fun p => ¬ p ∣ N ∧ ((N - p : ℕ) : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3)
  set S3 := S.filter (fun p => ¬ p ∣ N ∧ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 < ((N - p : ℕ) : ℝ))
  have hSsub : S ⊆ (S1 ∪ S2) ∪ S3 := fun p hp => by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p ∣ N
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · by_cases h2 : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3
      · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
      · exact Or.inr ⟨hp, h1, lt_of_not_ge h2⟩
  have hS1_le : (S1.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hsub : S1 ⊆ N.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2, by omega⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (S1.card : ℝ) ≤ _).trans (card_primeFactors_le_two_log N (by omega))
  have hS2_le : (S2.card : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1 := by
    have hL0 : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    have hinj : S2.card ≤ (Finset.range (Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
      · intro p hp
        have hle := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).1
        dsimp only at heq; omega
    rw [Finset.card_range] at hinj
    have hcast : (S2.card : ℝ) ≤ (Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) : ℝ) + 1 := by exact_mod_cast hinj
    linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg N) (pow_nonneg hL0.le 3))]
  have hS3_le : (S3.card : ℝ) ≤ ∑ d ∈ D,
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) := by
    have hcov : S3 ⊆ D.biUnion (fun d => (Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)) := by
      intro p hp
      obtain ⟨hpS, hnd, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpR, hpr, hcf, hPp⟩ := Finset.mem_filter.mp hpS
      obtain ⟨q, hqp, hqdvd, hdD, _⟩ := hcover p (Finset.mem_range.mp hpR) hpr hnd hgt hcf hPp
      have hd_dvd : (N - p) / q ∣ N - p := Nat.div_dvd_of_dvd hqdvd
      have hback : (N - p) / ((N - p) / q) = q := by
        have hpos : 0 < N - p := by have := Finset.mem_range.mp hpR; omega
        have hd_pos : 0 < (N - p) / q := Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hqp.pos
        exact Nat.div_eq_of_eq_mul_left hd_pos (Nat.mul_div_cancel' hqdvd).symm
      exact Finset.mem_biUnion.mpr ⟨(N - p) / q, hdD, Finset.mem_filter.mpr ⟨hpR, hpr, hd_dvd, by rw [hback]; exact hqp⟩⟩
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have htot : S.card ≤ S1.card + S2.card + S3.card :=
    (Finset.card_le_card hSsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have htotR : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast htot
  linarith

/-- Largest prime factor extraction: for `m ≥ 2` with `cardFactors m = r + 1`, there is a prime `q ∣ m`
    with `m ≤ q^(r + 1)`, `cardFactors (m / q) = r`, and `1 ≤ m / q`. -/
theorem exists_maxPrime_factor {m r : ℕ} (hm : 2 ≤ m) (hcf : ArithmeticFunction.cardFactors m = r + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m ≤ q ^ (r + 1) ∧ 1 ≤ m / q ∧ ArithmeticFunction.cardFactors (m / q) = r := by
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  let q := m.primeFactors.max' hne
  have hqmem : q ∈ m.primeFactors := Finset.max'_mem _ hne
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
  have hle_pow : m ≤ q ^ (r + 1) := by
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    have hlen : m.primeFactorsList.length = r + 1 := by rw [← cardFactors_eq_length, hcf]
    rw [← hprod, ← hlen]
    refine list_prod_le_pow m.primeFactorsList q fun p hp => ?_
    have hp' := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact Finset.le_max' m.primeFactors p (Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2, by omega⟩)
  have hmq_pos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqp.pos
  have hcf_mul : ArithmeticFunction.cardFactors m =
      ArithmeticFunction.cardFactors q + ArithmeticFunction.cardFactors (m / q) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hqdvd]
    exact ArithmeticFunction.cardFactors_mul hqp.ne_zero (by omega)
  rw [ArithmeticFunction.cardFactors_apply_prime hqp] at hcf_mul
  exact ⟨q, hqp, hqdvd, hle_pow, hmq_pos, by omega⟩

/-- Universal sieve upper bound on error divisors (`¬ Squarefree`, `d > N^δs`, or `∃ p ≤ L^B`): `o(Hval (r + 1) N)`. -/
theorem sieve_sum_universal_err_o {r : ℕ} (hr : 1 ≤ r) {B δs τ : ℝ}
    (hB : 1 ≤ B) (hδs : 0 < δs) (hδs1 : δs ≤ 1 / 2) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let Derr := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
      (∑ d ∈ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)) ≤
        τ * Hval (r + 1) N := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  obtain ⟨X0, hX0, hSieve⟩ := two_linear_sieve_nat 1 one_pos
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  let K : ℝ := 5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  have hK0 : 0 < K := by positivity
  let C_const : ℝ := Real.log ((r : ℝ) / δs) + 2 * CM + Real.log B + |MM| + CM + 4
  have herr_tend : Tendsto (fun N : ℕ =>
      K * (Nat.factorial r : ℝ) *
        ((2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (N : ℝ))) +
          ((C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ)))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    have h2 : Tendsto (fun N : ℕ => C_const * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    have h3 : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ))) * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hll
      have hmul := hlo.mul (tendsto_const_nhds (x := (2 : ℝ) ^ (r - 1)))
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hll.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
      dsimp only [Function.comp_apply]; rw [Real.rpow_one]; ring
    have h23 : Tendsto (fun N : ℕ => (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
      convert (h2.add h3) using 1
      · funext N; ring
      · simp
    convert ((tendsto_const_nhds (x := K * (Nat.factorial r : ℝ))).mul (h1.add h23)) using 1
    simp
  have hX_ev : ∀ᶠ N : ℕ in atTop, X0 ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X0)
  have hNδ_ev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (δs / (r : ℝ)) ∧ 1 ≤ (δs / (r : ℝ)) * Real.log (N : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < δs / (r : ℝ))).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
    have h2 := hlog.eventually (eventually_ge_atTop ((r : ℝ) / δs))
    filter_upwards [h1, h2] with N h1N h2N
    refine ⟨h1N, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h2N (by positivity : 0 ≤ δs / (r : ℝ))
    have hcancel : (δs / (r : ℝ)) * ((r : ℝ) / δs) = 1 := by field_simp [hδs.ne', (show (r : ℝ) ≠ 0 by positivity)]
    linarith
  have hcomb : ∀ᶠ N : ℕ in atTop, Even N →
      let Derr := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
      (∑ d ∈ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)) ≤
        τ * Hval (r + 1) N := by
    filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hll.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))), hX_ev, hNδ_ev,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp herr_tend τ hτ)] with N hN10 hL3 hll_big hXN hNδ herr hev
    intro Derr
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hll0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hll_big)
    have hll2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hll_big
    -- Per-`d` sieve bound
    have hper_d : ∀ d ∈ Derr,
        (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hdI, hcf, hcop, hNd, _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hbd := hSieve N d hev hd1 hcop (hXN.trans hNd)
      have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd
        rwa [Real.log_rpow hN0] at h1
      have hlog_inv : 1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 ≤ (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
        have hpos1 : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ)) ^ 2 := by positivity
        have hsq := pow_le_pow_left₀ (by positivity) hlog_lo 2
        have h1 := one_div_le_one_div_of_le hpos1 hsq
        refine h1.trans_eq ?_
        have hr0 : 2 * ((r : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hr0, hL0.ne']
      have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
      calc _ ≤ (4 + 1) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 := hbd
        _ = (5 * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) := by ring
        _ ≤ (5 * Sval N * (2 : ℝ) ^ r * ((N : ℝ) / (d : ℝ))) * ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
            have := Sval_pos N
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho (by positivity)) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K]; ring
    -- Bound `∑_{p ≤ N} 1/p ≤ 2 * log log N`
    have hMsum_N : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
      have hbig : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hll_big
      linarith [le_abs_self MM]
    -- Split `Derr ⊆ D1 ∪ D2 ∪ D3`
    let D1 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ¬ Squarefree d)
    let P2 : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (δs / (r : ℝ)) < (p : ℝ))
    let D2 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ P2, p ∣ d)
    let P3 : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor ((Real.log (N : ℝ)) ^ B))).filter Nat.Prime
    let D3 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ P3, p ∣ d)
    have hDsub : Derr ⊆ (D1 ∪ D2) ∪ D3 := by
      intro d hd
      obtain ⟨hdI, hcf, _, _, hcond⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      rcases hcond with hnsq | hgt | ⟨p, hp, hple⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdI, hcf, hnsq⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdI, hcf, ?_⟩))
        have hne : d.primeFactors.Nonempty := by
          have hdne1 : d ≠ 1 := fun h => by subst h; simp at hcf; omega
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne1
          exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
        let q := d.primeFactors.max' hne
        have hqm := Finset.max'_mem d.primeFactors hne
        have hqp := Nat.prime_of_mem_primeFactors hqm
        have hqd := Nat.dvd_of_mem_primeFactors hqm
        have hd_le_qr : d ≤ q ^ r := by
          have hprod := Nat.prod_primeFactorsList (by omega : d ≠ 0)
          have hlen : d.primeFactorsList.length = r := by rw [← cardFactors_eq_length, hcf]
          rw [← hprod, ← hlen]
          exact list_prod_le_pow d.primeFactorsList q fun l hl => by
            have hl' := (Nat.mem_primeFactorsList (by omega)).mp hl
            exact Finset.le_max' d.primeFactors l (Nat.mem_primeFactors.mpr ⟨hl'.1, hl'.2, by omega⟩)
        have hqgt : (N : ℝ) ^ (δs / (r : ℝ)) < (q : ℝ) := by
          by_contra hle; rw [not_lt] at hle
          have h1 : (d : ℝ) ≤ ((q : ℝ)) ^ r := by exact_mod_cast hd_le_qr
          have h2 : ((q : ℝ)) ^ r ≤ ((N : ℝ) ^ (δs / (r : ℝ))) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg q) hle r
          have h3 : ((N : ℝ) ^ (δs / (r : ℝ))) ^ r = (N : ℝ) ^ δs := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, div_mul_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
          linarith
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_lt.le, (Nat.le_of_dvd (by omega) hqd).trans hdN⟩, hqp, hqgt⟩, hqd⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdI, hcf, p, ?_, Nat.dvd_of_mem_primeFactors hp⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.le_floor hple⟩,
          Nat.prime_of_mem_primeFactors hp⟩
    -- Bound each of `D1`, `D2`, `D3`
    have hD1_le : ∑ d ∈ D1, (1 : ℝ) / (d : ℝ) ≤ 2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) :=
      (sum_inv_cardFactors_nonsqf_le N r).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _) (by norm_num))
    have hP2_le : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ Real.log ((r : ℝ) / δs) + 2 * CM := by
      have huv : (N : ℝ) ^ (δs / (r : ℝ)) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega)
          (show δs / (r : ℝ) ≤ 1 by
            have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            rw [div_le_one (by positivity)]; linarith)
      have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hMert hNδ.1 huv)).2
      rw [Nat.floor_natCast, Real.log_rpow hN0] at hdiff
      have hlog_sub : Real.log (Real.log (N : ℝ)) - Real.log ((δs / (r : ℝ)) * Real.log (N : ℝ)) = Real.log ((r : ℝ) / δs) := by
        rw [Real.log_mul (by positivity) hL0.ne', Real.log_div hδs.ne' (by positivity), Real.log_div (by positivity) hδs.ne']; ring
      rw [hlog_sub] at hdiff
      have hCM1 : 2 * CM / ((δs / (r : ℝ)) * Real.log (N : ℝ)) ≤ 2 * CM := div_le_self (by linarith) hNδ.2
      change ∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (δs / (r : ℝ)) < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ _
      linarith
    have hP3_le : ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ≤ Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4 := by
      have hLB2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
        (show (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; linarith).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      have h1 := (abs_le.mp (hMert ((Real.log (N : ℝ)) ^ B) hLB2)).2
      rw [Real.log_rpow hL0, Real.log_mul (by linarith) hll0.ne'] at h1
      have hCM1 : CM / (B * Real.log (Real.log (N : ℝ))) ≤ CM := div_le_self hCM.le (by nlinarith)
      change ∑ p ∈ (Finset.Icc (1 : ℕ) (Nat.floor ((Real.log (N : ℝ)) ^ B))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ _
      linarith [le_abs_self MM]
    have hD2_le : ∑ d ∈ D2, (1 : ℝ) / (d : ℝ) ≤ (Real.log ((r : ℝ) / δs) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := sum_inv_cardFactors_with_prime_le N (r - 1) P2 fun p hp => (Finset.mem_filter.mp hp).2.1
      rw [Nat.sub_add_cancel hr] at h1
      exact h1.trans (mul_le_mul hP2_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by
          have : 0 ≤ ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith))
    have hD3_le : ∑ d ∈ D3, (1 : ℝ) / (d : ℝ) ≤ (Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4) *
        (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := sum_inv_cardFactors_with_prime_le N (r - 1) P3 fun p hp => (Finset.mem_filter.mp hp).2
      rw [Nat.sub_add_cancel hr] at h1
      exact h1.trans (mul_le_mul hP3_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by
          have : 0 ≤ ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith))
    have hsum_inv_Derr : ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ) ≤
        2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) +
          (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have hU12 : ∑ d ∈ D1 ∪ D2, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ D1, (1 : ℝ) / (d : ℝ) + ∑ d ∈ D2, (1 : ℝ) / (d : ℝ) := by
        have := Finset.sum_union_inter (s₁ := D1) (s₂ := D2) (f := fun d => (1 : ℝ) / (d : ℝ))
        have hnn : 0 ≤ ∑ d ∈ D1 ∩ D2, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hU123 : ∑ d ∈ (D1 ∪ D2) ∪ D3, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ D1 ∪ D2, (1 : ℝ) / (d : ℝ) + ∑ d ∈ D3, (1 : ℝ) / (d : ℝ) := by
        have := Finset.sum_union_inter (s₁ := D1 ∪ D2) (s₂ := D3) (f := fun d => (1 : ℝ) / (d : ℝ))
        have hnn : 0 ≤ ∑ d ∈ (D1 ∪ D2) ∩ D3, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hDsub fun _ _ _ => by positivity
      have hsumC : (Real.log ((r : ℝ) / δs) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) +
          (Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) =
          (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
        dsimp only [C_const]; ring
      linarith
    -- Compare `K * sum_inv_Derr` against `τ * (log log N)^r / r!`
    have hK_le_τ : K * (∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) ≤ τ * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      have hpow_le : (Real.log (Real.log (N : ℝ))) ^ (r - 2) ≤ (Real.log (Real.log (N : ℝ))) ^ (r - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
          (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hbound : K * (∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) ≤
          (K * (Nat.factorial r : ℝ) *
            ((2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (N : ℝ))) +
              ((C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ))))) *
          ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
        have h1 : 2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) ≤
            2 * (2 : ℝ) ^ (r - 2) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
          rw [mul_pow]; nlinarith [show 0 ≤ 2 * (2 : ℝ) ^ (r - 2) by positivity]
        have h2 : (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) =
            (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
          rw [mul_pow]; ring
        have h3 : ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ) ≤
            (2 * (2 : ℝ) ^ (r - 2) + (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1)) *
              (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by linarith
        refine (mul_le_mul_of_nonneg_left h3 hK0.le).trans_eq ?_
        rw [hpow_r]
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        field_simp [hf, hll0.ne']
      rw [Real.dist_eq, sub_zero] at herr
      exact hbound.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans herr.le) (by positivity))
    calc ∑ d ∈ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)
        ≤ ∑ d ∈ Derr, K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_d
      _ = (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (K * ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (τ * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le_τ (by have := Sval_pos N; positivity)
      _ = τ * Hval (r + 1) N := by unfold Hval; simp only [Nat.add_sub_cancel]; ring
  exact eventually_atTop.mp hcomb

/-- Upper bound `piJ j N ≤ (4 + ε) * Hval j N` for every `1 ≤ j ≤ 7`. -/
theorem piJ_upper_le_seven {j : ℕ} (hj1 : 1 ≤ j) (_hj7 : j ≤ 7) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (piJ j N : ℝ) ≤ (4 + ε) * Hval j N := by
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    obtain ⟨X0, hX0, hSieve⟩ := two_linear_sieve_nat ε hε
    refine ⟨max (Nat.ceil X0) 4, fun N hN hev => ?_⟩
    have hNX0 : X0 ≤ (N : ℝ) / (1 : ℕ) := by
      rw [Nat.cast_one, div_one]; exact (Nat.le_ceil X0).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    have hbd := hSieve N 1 hev le_rfl (Nat.coprime_one_left N) hNX0
    have hpi : piJ 1 N = ((Finset.range N).filter (fun p => p.Prime ∧ 1 ∣ N - p ∧ ((N - p) / 1).Prime)).card := by
      unfold piJ; congr 1; ext p; simp only [Finset.mem_filter, one_dvd, true_and, Nat.div_one]
      constructor
      · rintro ⟨hR, hpr, hcf⟩
        have hm0 : N - p ≠ 0 := by have := Finset.mem_range.mp hR; omega
        refine ⟨hR, hpr, ?_⟩
        rw [cardFactors_eq_length] at hcf
        obtain ⟨q, hql⟩ := List.length_eq_one_iff.mp hcf
        have hqpr : q.Prime := ((Nat.mem_primeFactorsList hm0).mp (by rw [hql]; simp)).1
        have hprod := Nat.prod_primeFactorsList hm0
        rw [hql, List.prod_singleton] at hprod; exact hprod ▸ hqpr
      · rintro ⟨hR, hpr, hNp⟩; exact ⟨hR, hpr, ArithmeticFunction.cardFactors_apply_prime hNp⟩
    rw [hpi]
    refine hbd.trans_eq ?_
    have hrho1 : rho 1 = 1 := by unfold rho; simp
    unfold Hval; rw [hrho1]; simp; ring
  · let r := j - 1
    have hr1 : 1 ≤ r := by omega
    have hj_eq : j = r + 1 := by omega
    rw [hj_eq]
    obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
    let δs : ℝ := min (1 / 200) (ε / 320)
    have hδs0 : 0 < δs := lt_min (by norm_num) (by positivity)
    have hδs_le : δs ≤ 1 / 200 := min_le_left _ _
    have hδs_eps : (4 + ε / 8) / (1 - δs) ^ 2 ≤ 4 + ε / 4 := by
      have h1 : δs ≤ ε / 320 := min_le_right _ _
      have h2 : 1 - 2 * δs ≤ (1 - δs) ^ 2 := by nlinarith [sq_nonneg δs]
      rw [div_le_iff₀ (pow_pos (by linarith) 2)]
      have h3 : (4 + ε / 4) * (1 - 2 * δs) ≤ (4 + ε / 4) * (1 - δs) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    obtain ⟨X0_m, _, hSieve_m⟩ := two_linear_sieve_nat (ε / 8) (by positivity)
    obtain ⟨N_err, hErr⟩ := sieve_sum_universal_err_o hr1 (B := 1) le_rfl hδs0 (by linarith) (τ := ε / 4) (by positivity)
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog
    have hfac_tend : Tendsto (fun N : ℕ => (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
        (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r) atTop (nhds 1) := by
      have ha : Tendsto (fun N : ℕ => 1 + 2 / (Real.log (N : ℝ) - 2)) atTop (nhds 1) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop (hlog.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))) using 1
        norm_num
      have hb : Tendsto (fun N : ℕ => 1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) atTop (nhds 1) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hll) using 1
        norm_num
      convert (ha.pow r).mul (hb.pow r) using 1
      simp
    have hlow_ev : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ∧
        2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) ≤
          (ε / 4) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
      have hL_big : ∀ᶠ N : ℕ in atTop, 4 * (Nat.factorial r : ℝ) / (ε * C2) + 2 ≤ Real.log (N : ℝ) :=
        hlog.eventually (eventually_ge_atTop _)
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually hlo,
        hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop (10 : ℕ), hL_big] with N hb hL4 hll1 hN10 hLb
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
      have hL0 : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
        show Real.log (N : ℝ) ^ (3 : ℝ) = Real.log (N : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3, one_mul] at hb
      have hhalf : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
        rw [le_div_iff₀ (pow_pos hL0 3)]
        calc (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (N : ℝ) ^ 3
            ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN0.le _)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      refine ⟨hhalf, ?_⟩
      have hC2 := C2_pos
      have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ r := one_le_pow₀ hll1
      have h2L : 2 * Real.log (N : ℝ) + 1 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
        have h1 : 2 * Real.log (N : ℝ) + 1 ≤ Real.log (N : ℝ) ^ 3 := by
          have hL2 : 16 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
          nlinarith
        exact h1.trans (hb.trans hhalf)
      have h2div : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) ≤
          (ε / 4) * (2 * C2) * (N : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity : 0 < (Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)]
        have h4 : 4 * (Nat.factorial r : ℝ) ≤ ε * C2 * Real.log (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hLb (show 0 ≤ ε * C2 by positivity)
          have hrew : ε * C2 * (4 * (Nat.factorial r : ℝ) / (ε * C2) + 2) = 4 * (Nat.factorial r : ℝ) + 2 * ε * C2 := by
            field_simp [hε.ne', hC2.ne']
          linarith [show 0 ≤ 2 * ε * C2 by positivity]
        have hrew : 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 3) * ((Nat.factorial r : ℝ) * Real.log (N : ℝ) ^ 2) =
            (2 * (Nat.factorial r : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
          field_simp [hL0.ne']
        rw [hrew, div_le_iff₀ hL0]
        nlinarith [hN0]
      have hmono : (ε / 4) * (2 * C2) * (N : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
          (ε / 4) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        gcongr
      linarith
    have hcomb : ∀ᶠ N : ℕ in atTop, Even N → (piJ (r + 1) N : ℝ) ≤ (4 + ε) * Hval (r + 1) N := by
      filter_upwards [eventually_ge_atTop (max N_err 100), hlog.eventually (eventually_ge_atTop (4 : ℝ)),
        hll.eventually (eventually_ge_atTop (2 : ℝ)),
        ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - δs by linarith)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X0_m),
        hlow_ev,
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hfac_tend (ε / (4 * (4 + ε / 4))) (by positivity))] with
        N hN hL4 hll2 hXm hlow hfac hev
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
      have hL0 : 0 < Real.log (N : ℝ) := by linarith
      have hll0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
      let Dmain := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
        (d : ℝ) ≤ (N : ℝ) ^ δs ∧ ∀ p ∈ d.primeFactors, Real.log (N : ℝ) < (p : ℝ))
      let Derr := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ)))
      have hsplit := split_by_maxPrime_card (show 10 ≤ N by omega) hr1 (fun _ => True) (Dmain ∪ Derr) fun p hpN hpr hnd hgt hcf _ => by
        have hm2 : 2 ≤ N - p := by
          have : (2 : ℝ) < ((N - p : ℕ) : ℝ) := by
            have h1 : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
              have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 9 ≤ N by omega
              calc (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
                    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
            linarith [hlow.1]
          exact_mod_cast this.le
        obtain ⟨q, hqp, hqdvd, hle_pow, hd1, hdcf⟩ := exists_maxPrime_factor hm2 hcf
        set d := (N - p) / q
        have hd_leN : d ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
        have hd_cop : Nat.Coprime d N := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hne
          have hld : l ∣ d := hlg.trans (Nat.gcd_dvd_left d N)
          have hlN : l ∣ N := hlg.trans (Nat.gcd_dvd_right d N)
          have hlm : l ∣ N - p := hld.trans (Nat.div_dvd_of_dvd hqdvd)
          have hlp : l ∣ p := (Nat.dvd_sub_iff_right hpN.le hlN).mp hlm
          exact hnd ((Nat.prime_dvd_prime_iff_eq hl hpr).mp hlp ▸ hlN)
        have hNd_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) := by
          have hq_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (q : ℝ) := by
            have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((q : ℝ)) ^ (r + 1) := by
              have hm_le : ((N - p : ℕ) : ℝ) ≤ ((q : ℝ)) ^ (r + 1) := by exact_mod_cast hle_pow
              linarith [hlow.1]
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1))
            rw [← Real.rpow_mul hN0.le, ← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_mul (Nat.cast_nonneg q)] at h2
            have hrew1 : ((1 : ℝ) / 2) * (1 / ((r : ℝ) + 1)) = 1 / (2 * ((r : ℝ) + 1)) := by
              rw [one_div_mul_one_div]
            have hrew2 : ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) + 1)) = 1 := by
              push_cast; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
            rwa [hrew1, hrew2, Real.rpow_one] at h2
          have hq_le : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
            have hmul : q * d ≤ N := by dsimp only [d]; rw [Nat.mul_div_cancel' hqdvd]; exact Nat.sub_le N p
            exact_mod_cast hmul
          exact hq_ge.trans hq_le
        refine ⟨q, hqp, hqdvd, ?_, hle_pow⟩
        by_cases hgood : Squarefree d ∧ (d : ℝ) ≤ (N : ℝ) ^ δs ∧ ∀ l ∈ d.primeFactors, Real.log (N : ℝ) < (l : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hgood.1, hgood.2.1, hgood.2.2⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, ?_⟩)
          by_cases hsq : Squarefree d
          · by_cases hle : (d : ℝ) ≤ (N : ℝ) ^ δs
            · have : ¬ ∀ l ∈ d.primeFactors, Real.log (N : ℝ) < (l : ℝ) := fun h => hgood ⟨hsq, hle, h⟩
              push Not at this; obtain ⟨l, hl, hll'⟩ := this
              exact Or.inr (Or.inr ⟨l, hl, by rwa [Real.rpow_one]⟩)
            · exact Or.inr (Or.inl (lt_of_not_ge hle))
          · exact Or.inl hsq
      have hpi_eq : (piJ (r + 1) N : ℝ) = (((Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧ True)).card : ℝ) := by
        unfold piJ; congr 2; ext p; simp
      rw [hpi_eq]
      -- Bound `Dmain` sum via `hSieve_m` + `sum_inv_sqf_card_le`
      have hDmain_le : ∑ d ∈ Dmain, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
          (4 + ε / 2) * Hval (r + 1) N := by
        have hper_m : ∀ d ∈ Dmain,
            (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
            (4 + ε / 4) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
          intro d hd
          obtain ⟨hdI, hcf, hcop, hsq, hdδ, hpf_lo⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
          have hNd : (N : ℝ) ^ (1 - δs) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
            calc (N : ℝ) ^ (1 - δs) * (d : ℝ) ≤ (N : ℝ) ^ (1 - δs) * (N : ℝ) ^ δs :=
                  mul_le_mul_of_nonneg_left hdδ (Real.rpow_nonneg hN0.le _)
              _ = (N : ℝ) := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
          have hbd := hSieve_m N d hev hd1 hcop (hXm.trans hNd)
          have hlog_lo : (1 - δs) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd
            rwa [Real.log_rpow hN0] at h1
          have h1mδ : 0 < 1 - δs := by linarith
          have hlog_inv : 1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 ≤ (1 / (1 - δs) ^ 2) / (Real.log (N : ℝ)) ^ 2 := by
            have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 - δs) * Real.log (N : ℝ)) ^ 2)
              (pow_le_pow_left₀ (by positivity) hlog_lo 2)
            refine h1.trans_eq ?_; field_simp [h1mδ.ne', hL0.ne']
          have hrho_le : rho d ≤ (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r := by
            unfold rho
            calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
                ≤ ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 2 / (Real.log (N : ℝ) - 2)) := by
                  refine Finset.prod_le_prod₀ (fun p hp => by
                    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
                    exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
                  have hlo := hpf_lo p (Finset.mem_filter.mp hp).1
                  have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
                    have : (p : ℝ) - 2 ≠ 0 := by linarith
                    field_simp; ring
                  rw [h1]
                  have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / (Real.log (N : ℝ) - 2) := by
                    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
                  linarith
              _ = (1 + 2 / (Real.log (N : ℝ) - 2)) ^ (d.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
              _ ≤ (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r := by
                  have hge1 : 1 ≤ 1 + 2 / (Real.log (N : ℝ) - 2) := by
                    have : 0 ≤ 2 / (Real.log (N : ℝ) - 2) := div_nonneg (by norm_num) (by linarith); linarith
                  refine pow_le_pow_right₀ hge1 ?_
                  calc (d.primeFactors.filter (fun p => 2 < p)).card ≤ d.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
                    _ ≤ d.primeFactorsList.length := by rw [Nat.primeFactors]; exact List.toFinset_card_le _
                    _ = r := by rw [← cardFactors_eq_length, hcf]
          have hS0 := Sval_pos N
          have hrho_nn : 0 ≤ (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r :=
            pow_nonneg (by have : 0 ≤ 2 / (Real.log (N : ℝ) - 2) := div_nonneg (by norm_num) (by linarith); linarith) r
          calc _ ≤ ((4 + ε / 8) * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) := by
                linarith [show (4 + ε / 8) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 =
                  ((4 + ε / 8) * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) by ring]
            _ ≤ ((4 + ε / 8) * Sval N * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r * ((N : ℝ) / (d : ℝ))) *
                  ((1 / (1 - δs) ^ 2) / (Real.log (N : ℝ)) ^ 2) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le (by positivity)) (by positivity))
                  hlog_inv (by positivity) (by positivity)
            _ = ((4 + ε / 8) / (1 - δs) ^ 2) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
                  (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by ring
            _ ≤ (4 + ε / 4) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
                  (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
                gcongr
        have hDmain_inv : ∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ) ≤
            (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
          have hsq_card : ∀ d ∈ Dmain, d ≤ N ∧ Squarefree d ∧ d.primeFactors.card = r := fun d hd => by
            obtain ⟨hdI, hcf, _, hsq, _, _⟩ := Finset.mem_filter.mp hd
            refine ⟨(Finset.mem_Icc.mp hdI).2, hsq, ?_⟩
            have hnd : d.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList (by have := (Finset.mem_Icc.mp hdI).1; omega)).mp hsq
            rw [Nat.primeFactors, List.toFinset_card_of_nodup hnd, ← cardFactors_eq_length, hcf]
          have hinv := sum_inv_sqf_card_le N r Dmain hsq_card
          have hMsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
              (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) * Real.log (Real.log (N : ℝ)) := by
            have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
            rw [Nat.floor_natCast] at h1
            have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
            have hrew : (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) * Real.log (Real.log (N : ℝ)) =
                Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by field_simp [hll0.ne']
            rw [hrew]; linarith [le_abs_self MM]
          calc ∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ)
              ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) := hinv
            _ ≤ ((1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) * Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum r) (by positivity)
            _ = (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
                rw [mul_pow]; ring
        rw [Real.dist_eq] at hfac
        have hfac_le : (4 + ε / 4) * ((1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
            (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r) ≤ 4 + ε / 2 := by
          have h1 : (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
              (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r ≤ 1 + ε / (4 * (4 + ε / 4)) := by
            linarith [(abs_lt.mp hfac).2]
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 + ε / 4)
          have h3 : (4 + ε / 4) * (1 + ε / (4 * (4 + ε / 4))) = 4 + ε / 2 := by field_simp [show 4 + ε / 4 ≠ 0 by positivity]; ring
          linarith
        have hS0 := Sval_pos N
        calc ∑ d ∈ Dmain, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)
            ≤ ∑ d ∈ Dmain, (4 + ε / 4) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
                (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_m
          _ = (4 + ε / 4) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
                (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ)) := by
              rw [Finset.mul_sum]
          _ ≤ (4 + ε / 4) * ((1 + 2 / (Real.log (N : ℝ) - 2)) ^ r * (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r) *
                Hval (r + 1) N := by
              have h1 := mul_le_mul_of_nonneg_left hDmain_inv
                (show 0 ≤ (4 + ε / 4) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) by
                  have : 0 ≤ 2 / (Real.log (N : ℝ) - 2) := div_nonneg (by norm_num) (by linarith); positivity)
              refine h1.trans_eq ?_; unfold Hval; simp only [Nat.add_sub_cancel]; ring
          _ ≤ (4 + ε / 2) * Hval (r + 1) N := mul_le_mul_of_nonneg_right hfac_le (by
              unfold Hval; simp only [Nat.add_sub_cancel]; positivity)
      have hDerr_le : ∑ d ∈ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
          (ε / 4) * Hval (r + 1) N := hErr N ((le_max_left _ _).trans hN) hev
      have hLow_H : 2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) ≤ (ε / 4) * Hval (r + 1) N := by
        refine hlow.2.trans ?_
        unfold Hval; simp only [Nat.add_sub_cancel]
        have hSge := Sval_ge_two_C2 N
        have h1 : (ε / 4) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) =
            (ε / 4) * ((2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        rw [h1]; gcongr
      have hunion_le : ∑ d ∈ Dmain ∪ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
          ∑ d ∈ Dmain, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) +
          ∑ d ∈ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) := by
        have := Finset.sum_union_inter (s₁ := Dmain) (s₂ := Derr)
          (f := fun d => (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ))
        have hnn : 0 ≤ ∑ d ∈ Dmain ∩ Derr, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      linarith
    exact eventually_atTop.mp hcomb



/-- Sieve upper bound on divisors having a prime factor `> zz ζ N`. -/
private theorem sieve_sum_high_prime_le {r : ℕ} (hr : 1 ≤ r) {ζ τ : ℝ}
    (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1) (hτ : 0 < τ)
    (hsmall : (5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ) *
      (2 * (2 : ℝ) ^ (r - 1) * (1 - ζ)) ≤ τ / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let Dhi := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ))
      (∑ d ∈ Dhi, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)) ≤
        τ * Hval (r + 1) N := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  obtain ⟨X0, _, hSieve⟩ := two_linear_sieve_nat 1 one_pos
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  let K : ℝ := 5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  have hK0 : 0 < K := by positivity
  have hrem_tend : Tendsto (fun N : ℕ => K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hll
  have hX_ev : ∀ᶠ N : ℕ in atTop, X0 ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X0)
  have hcomb : ∀ᶠ N : ℕ in atTop, Even N →
      let Dhi := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ))
      (∑ d ∈ Dhi, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)) ≤
        τ * Hval (r + 1) N := by
    filter_upwards [eventually_ge_atTop (10 : ℕ), hlog.eventually (eventually_ge_atTop (4 : ℝ)),
      hll.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))), hX_ev,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hrem_tend (τ / 2) (by positivity))] with
      N hN10 hL4 hll_big hXN hrem hev
    intro Dhi
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hll0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hll_big)
    have hper_d : ∀ d ∈ Dhi,
        (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hdI, hcf, hcop, hNd, _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hbd := hSieve N d hev hd1 hcop (hXN.trans hNd)
      have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd
        rwa [Real.log_rpow hN0] at h1
      have hlog_inv : 1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 ≤ (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ)) ^ 2)
          (pow_le_pow_left₀ (by positivity) hlog_lo 2)
        refine h1.trans_eq ?_; field_simp [show 2 * ((r : ℝ) + 1) ≠ 0 by positivity, hL0.ne']
      have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
      have := Sval_pos N
      calc _ ≤ (4 + 1) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 := hbd
        _ = (5 * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) := by ring
        _ ≤ (5 * Sval N * (2 : ℝ) ^ r * ((N : ℝ) / (d : ℝ))) * ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho (by positivity)) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K]; ring
    have hMsum_N : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
      have hbig : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hll_big
      linarith [le_abs_self MM]
    let Phi : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ KcSieveInterior.zz ζ N < (p : ℝ))
    have hPhi_le : ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ≤ (1 - ζ) * Real.log (Real.log (N : ℝ)) + 2 * CM := by
      have hz2 : 2 ≤ KcSieveInterior.zz ζ N := by
        unfold KcSieveInterior.zz KcSieveParameters.cutoff
        have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ ζ := Real.one_le_rpow (by linarith) (by linarith)
        linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_exp.mpr h1]
      have hzN : KcSieveInterior.zz ζ N ≤ (N : ℝ) := by
        unfold KcSieveInterior.zz KcSieveParameters.cutoff
        have h1 : Real.log (N : ℝ) ^ ζ ≤ Real.log (N : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hζ1.le
        exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log hN0)
      have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hMert hz2 hzN)).2
      rw [Nat.floor_natCast] at hdiff
      have hlogz : Real.log (KcSieveInterior.zz ζ N) = Real.log (N : ℝ) ^ ζ := Real.log_exp _
      have hloglogz : Real.log (Real.log (KcSieveInterior.zz ζ N)) = ζ * Real.log (Real.log (N : ℝ)) := by
        rw [hlogz, Real.log_rpow hL0]
      rw [hloglogz, hlogz] at hdiff
      have hCM1 : 2 * CM / Real.log (N : ℝ) ^ ζ ≤ 2 * CM :=
        div_le_self (by linarith) (Real.one_le_rpow (by linarith) (by linarith))
      change ∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ KcSieveInterior.zz ζ N < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ _
      linarith
    have hDhi_sub : Dhi ⊆ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ Phi, p ∣ d) := by
      intro d hd
      obtain ⟨hdI, hcf, _, _, p, hp, hpz⟩ := Finset.mem_filter.mp hd
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpN : p ≤ N := (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hdI).1; omega) hpd).trans (Finset.mem_Icc.mp hdI).2
      exact Finset.mem_filter.mpr ⟨hdI, hcf, p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hpN⟩, hpr, hpz⟩, hpd⟩
    have hsum_inv : ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ) ≤
        ((1 - ζ) * Real.log (Real.log (N : ℝ)) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hDhi_sub fun _ _ _ => by positivity
      have h2 := sum_inv_cardFactors_with_prime_le N (r - 1) Phi fun p hp => (Finset.mem_filter.mp hp).2.1
      rw [Nat.sub_add_cancel hr] at h2
      have hPhi_nn : 0 ≤ (1 - ζ) * Real.log (Real.log (N : ℝ)) + 2 * CM := by
        have : 0 ≤ (1 - ζ) * Real.log (Real.log (N : ℝ)) := mul_nonneg (by linarith) hll0.le
        linarith
      exact h1.trans (h2.trans (mul_le_mul hPhi_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) hPhi_nn))
    have hK_le : K * ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ) ≤ τ * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
          (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have h1 : K * ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ) ≤
          (K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) +
            K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ))) *
          ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hsum_inv hK0.le).trans_eq ?_
        rw [mul_pow, hpow_r]
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        field_simp [hf, hll0.ne']
      have h2 : K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) ≤ τ / 2 := by
        have hpos : 0 ≤ K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) := by
          have : 0 ≤ 1 - ζ := by linarith
          positivity
        have hsmall' : 2 * (K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ))) ≤ τ / 2 := by
          dsimp only [K]; linarith [hsmall]
        linarith
      rw [Real.dist_eq, sub_zero] at hrem
      have h3 : K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ)) ≤ τ / 2 :=
        (le_abs_self _).trans hrem.le
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc ∑ d ∈ Dhi, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ)
        ≤ ∑ d ∈ Dhi, K * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_d
      _ = (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (K * ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (τ * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le (by have := Sval_pos N; positivity)
      _ = τ * Hval (r + 1) N := by unfold Hval; simp only [Nat.add_sub_cancel]; ring
  exact eventually_atTop.mp hcomb

/-- Helper for `piJ_upper_bad`: bound the contribution of non-3-separated `r`-tuples `Dnon3`. -/
private theorem piJ_bad_Dnon3_le {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ} {ζ B δs ε : ℝ} {N : ℕ}
    (hN0 : (0 : ℝ) < (N : ℝ)) (hL0 : 0 < Real.log (N : ℝ)) (hll0 : 0 < Real.log (Real.log (N : ℝ)))
    (hev : Even N) (hε : 0 < ε) {X0_e : ℝ}
    (hXe : X0_e ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))))
    (hSieve_e : ∀ N d : ℕ, Even N → 1 ≤ d → Nat.Coprime d N → X0_e ≤ (N : ℝ) / (d : ℝ) →
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        (4 + 1) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2)
    (h3s : dist ((∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) 0 <
      (ε / 64) / ((5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ))) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
        (d : ℝ) ≤ (N : ℝ) ^ δs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S)),
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
    (ε / 64) * Hval (r + 1) N := by
  let K_e : ℝ := 5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  let Dnon3 := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S))
  change ∑ d ∈ Dnon3, _ ≤ _
  have hper : ∀ d ∈ Dnon3,
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      K_e * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    obtain ⟨hdI, hcf, hcop, _, _, hNd, _⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hbd := hSieve_e N d hev hd1 hcop (hXe.trans hNd)
    have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd; rwa [Real.log_rpow hN0] at h1
    have hlog_inv : 1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 ≤ (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ)) ^ 2)
        (pow_le_pow_left₀ (by positivity) hlog_lo 2)
      refine h1.trans_eq ?_; field_simp [show 2 * ((r : ℝ) + 1) ≠ 0 by positivity, hL0.ne']
    have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
    have hS0 := Sval_pos N
    calc _ ≤ (5 * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) := by
          linarith [show (4 + 1) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 =
            (5 * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) by ring]
      _ ≤ (5 * Sval N * (2 : ℝ) ^ r * ((N : ℝ) / (d : ℝ))) * ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho (by positivity)) (by positivity))
            hlog_inv (by positivity) (by positivity)
      _ = K_e * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K_e]; ring
  have hinv : ∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ) ≤
      ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hinj : Set.InjOn Nat.primeFactors (↑Dnon3 : Set ℕ) := fun a ha b hb heq => by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.2.1,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2.2.2.1, heq]
    have hsub : Dnon3.image Nat.primeFactors ⊆ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S) := by
      intro S hS; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS; exact (Finset.mem_filter.mp hd).2.2.2.2.2.2
    have heq : ∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ) = ∑ S ∈ Dnon3.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2.2.1]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
  rw [Real.dist_eq, sub_zero] at h3s
  have h3s' : ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      ((ε / 64) / (K_e * (Nat.factorial r : ℝ))) * (Real.log (Real.log (N : ℝ))) ^ r := by
    have h1 := (le_abs_self _).trans h3s.le
    exact (div_le_iff₀ (pow_pos hll0 r)).mp h1
  have hS0 := Sval_pos N
  calc _ ≤ K_e * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (∑ d ∈ Dnon3, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ K_e * (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          (((ε / 64) / (K_e * (Nat.factorial r : ℝ))) * (Real.log (Real.log (N : ℝ))) ^ r) :=
        mul_le_mul_of_nonneg_left (hinv.trans h3s') (by positivity)
    _ = (ε / 64) * Hval (r + 1) N := by
        unfold Hval; simp only [Nat.add_sub_cancel]
        have hKe0 : K_e ≠ 0 := by positivity
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        field_simp [hKe0, hf]

/-- Helper for `piJ_upper_bad`: bound the contribution of bad-occupancy `r`-tuples `Dbad`. -/
private theorem piJ_bad_Dbad_le {r : ℕ} {θ : ℕ → ℝ} {ζ B δs τ_s MbadZ M1 ε : ℝ} {N : ℕ}
    (hN0 : (0 : ℝ) < (N : ℝ)) (hL4 : 4 ≤ Real.log (N : ℝ)) (hll0 : 0 < Real.log (Real.log (N : ℝ)))
    (hB : 12 ≤ B) (hδs_200 : δs ≤ 1 / 200) (hτs : 0 < τ_s) (hε : 0 < ε) (hev : Even N)
    (hMbad_nn : 0 ≤ MbadZ) (hM1_eq : M1 = MbadZ + 1) (hMbad_close : MbadZ ≤ multinomBad r θ + ε / 512)
    (hδs_sieve : (4 + τ_s) / (1 - δs) ^ 2 ≤ 4 + ε / (128 * M1))
    {X0_m : ℝ} (hXm : X0_m ≤ (N : ℝ) ^ (1 - δs))
    (hSieve_m : ∀ N d : ℕ, Even N → 1 ≤ d → Nat.Coprime d N → X0_m ≤ (N : ℝ) / (d : ℝ) →
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        (4 + τ_s) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2)
    (hocc : dist ((Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) MbadZ < min (1 / 2) (ε / 512))
    (hrhoT : dist ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r) 1 < ε / (512 * (4 + ε / (128 * M1)) * M1)) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
        (d : ℝ) ≤ (N : ℝ) ^ δs ∧
        d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter
          (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card))),
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
    (4 * multinomBad r θ + ε / 16) * Hval (r + 1) N := by
  let Dbad := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter
      (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)))
  change ∑ d ∈ Dbad, _ ≤ _
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have h1mδs : 0 < 1 - δs := by linarith
  have hM1 : 1 ≤ M1 := by linarith
  have hM1_pos : 0 < M1 := by linarith
  have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
    unfold lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
  have hLB_gt2 : 2 < (Real.log (N : ℝ)) ^ B := by
    have : (4 : ℝ) ^ (12 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
      (Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
    linarith [show (4 : ℝ) ^ (12 : ℝ) = 16777216 by norm_num]
  have hLB_sub : 0 < (Real.log (N : ℝ)) ^ B - 2 := by linarith
  have hper : ∀ d ∈ Dbad,
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
        (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    obtain ⟨hdI, _, hcop, _, hdδs, hpfB⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hNd : (N : ℝ) ^ (1 - δs) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
      calc (N : ℝ) ^ (1 - δs) * (d : ℝ) ≤ (N : ℝ) ^ (1 - δs) * (N : ℝ) ^ δs :=
            mul_le_mul_of_nonneg_left hdδs (Real.rpow_nonneg hN0.le _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
    have hbd := hSieve_m N d hev hd1 hcop (hXm.trans hNd)
    have hlog_lo : (1 - δs) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd; rwa [Real.log_rpow hN0] at h1
    have hlog_inv : 1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 ≤ (1 / (1 - δs) ^ 2) / (Real.log (N : ℝ)) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 - δs) * Real.log (N : ℝ)) ^ 2)
        (pow_le_pow_left₀ (by positivity) hlog_lo 2)
      refine h1.trans_eq ?_; field_simp [h1mδs.ne', hL0.ne']
    have hrho_le : rho d ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r := by
      unfold rho
      have hsubU := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpfB).1).1
      calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
          ≤ ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) := by
            refine Finset.prod_le_prod₀ (fun p hp => by
              have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
              exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
            have hlo := (Finset.mem_filter.mp (hsubU (Finset.mem_filter.mp hp).1)).2.2.1
            rw [hexp_lam] at hlo
            have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
              have : (p : ℝ) - 2 ≠ 0 := by linarith
              field_simp; ring
            rw [h1]
            have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
              rw [div_le_div_iff₀ (by linarith) hLB_sub]; linarith
            linarith
        _ = (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ (d.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
        _ ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r := by
            have hge1 : 1 ≤ 1 + 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
              have : 0 ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := by positivity
              linarith
            exact pow_le_pow_right₀ hge1 ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpfB).1).2)
    have hS0 := Sval_pos N
    have hrho_nn : 0 ≤ rho d := le_trans zero_le_one (rho_ge_one d)
    calc _ ≤ ((4 + τ_s) * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) := by
          linarith [show (4 + τ_s) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2 =
            ((4 + τ_s) * Sval N * rho d * ((N : ℝ) / (d : ℝ))) * (1 / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2) by ring]
      _ ≤ ((4 + τ_s) * Sval N * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r * ((N : ℝ) / (d : ℝ))) *
            ((1 / (1 - δs) ^ 2) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le (by positivity)) (by positivity))
            hlog_inv (by positivity) (by positivity)
      _ = ((4 + τ_s) / (1 - δs) ^ 2) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
            (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by ring
      _ ≤ (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
            (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by gcongr
  have hinv : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) ≤ (MbadZ + min (1 / 2) (ε / 512)) * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
    have hinj : Set.InjOn Nat.primeFactors (↑Dbad : Set ℕ) := fun a ha b hb heq => by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.2.1,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2.2.2.1, heq]
    have hsub : Dbad.image Nat.primeFactors ⊆ ((U_primes ζ B N).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)) := by
      intro S hS; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS; exact (Finset.mem_filter.mp hd).2.2.2.2.2
    have heq : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) = ∑ S ∈ Dbad.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2.2.1]
    have h1 : ∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ) ≤
        ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    rw [Real.dist_eq] at hocc
    have h2 : (Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter
          (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r ≤ MbadZ + min (1 / 2) (ε / 512) := by
      linarith [(abs_lt.mp hocc).2]
    have h3 := (div_le_iff₀ (pow_pos hll0 r)).mp h2
    have h4 : ∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
          ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (MbadZ + min (1 / 2) (ε / 512)) * ((Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial r : ℝ))]
      linarith
    exact h1.trans h4
  rw [Real.dist_eq] at hrhoT
  have hrho_up : (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r ≤ 1 + ε / (512 * (4 + ε / (128 * M1)) * M1) := by
    linarith [(abs_lt.mp hrhoT).2]
  have hconst_le : (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r * (MbadZ + min (1 / 2) (ε / 512)) ≤
      4 * multinomBad r θ + ε / 16 := by
    have hA : (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r ≤ 4 + ε / (64 * M1) := by
      have h1 := mul_le_mul_of_nonneg_left hrho_up (by positivity : 0 ≤ 4 + ε / (128 * M1))
      have h2 : (4 + ε / (128 * M1)) * (1 + ε / (512 * (4 + ε / (128 * M1)) * M1)) =
          4 + ε / (128 * M1) + ε / (512 * M1) := by
        field_simp [show 4 + ε / (128 * M1) ≠ 0 by positivity, hM1_pos.ne']
      have h3 : ε / (128 * M1) + ε / (512 * M1) ≤ ε / (64 * M1) := by
        have : 0 < ε / (512 * M1) := by positivity
        linarith [show ε / (128 * M1) = 4 * (ε / (512 * M1)) by ring, show ε / (64 * M1) = 8 * (ε / (512 * M1)) by ring]
      linarith
    have hB' : MbadZ + min (1 / 2) (ε / 512) ≤ M1 := by linarith [min_le_left (1 / 2 : ℝ) (ε / 512)]
    have hC' : MbadZ + min (1 / 2) (ε / 512) ≤ multinomBad r θ + ε / 256 := by
      linarith [min_le_right (1 / 2 : ℝ) (ε / 512)]
    have hD' : (4 + ε / (64 * M1)) * (MbadZ + min (1 / 2) (ε / 512)) ≤ 4 * (multinomBad r θ + ε / 256) + ε / 64 := by
      have h1 : (ε / (64 * M1)) * (MbadZ + min (1 / 2) (ε / 512)) ≤ (ε / (64 * M1)) * M1 :=
        mul_le_mul_of_nonneg_left hB' (by positivity)
      have h2 : (ε / (64 * M1)) * M1 = ε / 64 := by field_simp [hM1_pos.ne']
      linarith
    have hnn_M : 0 ≤ MbadZ + min (1 / 2) (ε / 512) := by
      have : 0 ≤ min (1 / 2 : ℝ) (ε / 512) := le_min (by norm_num) (by positivity)
      linarith
    have hE' := mul_le_mul_of_nonneg_right hA hnn_M
    linarith
  have hS0 := Sval_pos N
  calc _ ≤ (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r *
        (Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (∑ d ∈ Dbad, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ (4 + ε / (128 * M1)) * (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r * (MbadZ + min (1 / 2) (ε / 512)) *
          Hval (r + 1) N := by
        refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
        unfold Hval; simp only [Nat.add_sub_cancel]; ring
    _ ≤ (4 * multinomBad r θ + ε / 16) * Hval (r + 1) N :=
        mul_le_mul_of_nonneg_right hconst_le (by unfold Hval; simp only [Nat.add_sub_cancel]; positivity)

/-- Single-`N` assembly step for `piJ_upper_bad`, isolated from `Mbad` definition and `Tendsto` filters. -/
private theorem piJ_bad_step {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ B δd δs τ_s MbadZ M1 ε X0_m X0_e : ℝ} {N : ℕ}
    (hB : 12 ≤ B) (hδ0 : 0 < δd) (hδs_le_δd : δs ≤ δd) (hδs_200 : δs ≤ 1 / 200)
    (hτs : 0 < τ_s) (hε : 0 < ε) (hN100 : 100 ≤ N) (hev : Even N)
    (hL4 : 4 ≤ Real.log (N : ℝ)) (hll2 : 2 ≤ Real.log (Real.log (N : ℝ)))
    (hMbad_nn : 0 ≤ MbadZ) (hM1_eq : M1 = MbadZ + 1) (hMbad_close : MbadZ ≤ multinomBad r θ + ε / 512)
    (hδs_sieve : (4 + τ_s) / (1 - δs) ^ 2 ≤ 4 + ε / (128 * M1))
    (hXm : X0_m ≤ (N : ℝ) ^ (1 - δs)) (hXe : X0_e ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))))
    (hSieve_m : ∀ N d : ℕ, Even N → 1 ≤ d → Nat.Coprime d N → X0_m ≤ (N : ℝ) / (d : ℝ) →
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        (4 + τ_s) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2)
    (hSieve_e : ∀ N d : ℕ, Even N → 1 ≤ d → Nat.Coprime d N → X0_e ≤ (N : ℝ) / (d : ℝ) →
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
        (4 + 1) * Sval N * rho d * ((N : ℝ) / (d : ℝ)) / (Real.log ((N : ℝ) / (d : ℝ))) ^ 2)
    (hlow : (N : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ∧
      2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) ≤
        (ε / 64) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2))
    (hCov : ∀ d0 : ℕ, 1 ≤ d0 → (d0 : ℝ) ≤ (N : ℝ) ^ δd → Nat.Coprime d0 N → Squarefree d0 →
      d0.primeFactors.card = r →
      (∀ p ∈ d0.primeFactors, Real.exp (lam0 B N) < (p : ℝ) ∧ (p : ℝ) ≤ KcSieveInterior.zz ζ N) →
      typfamBlk θ B r N (HnBlk θ B r N d0) →
      (∀ i ∈ Finset.Icc 1 (Bk θ B N r), omegaBlk B N i d0 ≤ 1) →
      d0 ∈ Munion θ B ζ δd r N)
    (hDerr_le : ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B)),
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      (ε / 64) * Hval (r + 1) N)
    (hDhi_le : ∑ d ∈ (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ)),
      (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      (ε / 64) * Hval (r + 1) N)
    (hocc : dist ((Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter
        (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) MbadZ < min (1 / 2) (ε / 512))
    (h3s : dist ((∑ S ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S),
        ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) 0 <
      (ε / 64) / ((5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ)))
    (hrhoT : dist ((1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r) 1 < ε / (512 * (4 + ε / (128 * M1)) * M1)) :
    (((Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧
        ∀ a' ∈ Munion θ B ζ δd r N, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ)))).card : ℝ) ≤
      (4 * multinomBad r θ + ε / 8) * Hval (r + 1) N := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hll0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hexp_lam : Real.exp (lam0 B N) = (Real.log (N : ℝ)) ^ B := by
    unfold lam0; rw [Real.rpow_def_of_pos hL0, mul_comm]
  let Derr := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
    (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
  let Dhi := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
    ∃ p ∈ d.primeFactors, KcSieveInterior.zz ζ N < (p : ℝ))
  let Dnon3 := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => ¬ is3SepBlk θ B r N S))
  let Dbad := (Finset.Icc 1 N).filter (fun d =>
    ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d N ∧ Squarefree d ∧
    (d : ℝ) ≤ (N : ℝ) ^ δs ∧
    d.primeFactors ∈ ((U_primes ζ B N).powersetCard r).filter (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)))
  let P_p : ℕ → Prop := fun p =>
    ∀ a' ∈ Munion θ B ζ δd r N, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ))
  have hsplit := split_by_maxPrime_card (show 10 ≤ N by omega) (show 1 ≤ r by omega) P_p ((Dbad ∪ Dnon3) ∪ (Derr ∪ Dhi))
    fun p hpN hpr hnd hgt hcf hPp => by
      have hhalf : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hlow.1
      have hm2 : 2 ≤ N - p := by
        have h1 : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 9 ≤ N by omega
          calc (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
        exact_mod_cast (by linarith : (2 : ℝ) ≤ ((N - p : ℕ) : ℝ))
      obtain ⟨q, hqp, hqdvd, hle_pow, hd1, hdcf⟩ := exists_maxPrime_factor hm2 hcf
      set d := (N - p) / q
      have hd_leN : d ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hd_cop : Nat.Coprime d N := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne
        obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hne
        have hlp : l ∣ p := (Nat.dvd_sub_iff_right hpN.le (hlg.trans (Nat.gcd_dvd_right d N))).mp
          ((hlg.trans (Nat.gcd_dvd_left d N)).trans (Nat.div_dvd_of_dvd hqdvd))
        exact hnd ((Nat.prime_dvd_prime_iff_eq hl hpr).mp hlp ▸ (hlg.trans (Nat.gcd_dvd_right d N)))
      have hNd_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (N : ℝ) / (d : ℝ) := by
        have hq_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (q : ℝ) := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((q : ℝ)) ^ (r + 1) := by
            have hm_le : ((N - p : ℕ) : ℝ) ≤ ((q : ℝ)) ^ (r + 1) := by exact_mod_cast hle_pow
            linarith
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1))
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_mul (Nat.cast_nonneg q)] at h2
          have hrew1 : ((1 : ℝ) / 2) * (1 / ((r : ℝ) + 1)) = 1 / (2 * ((r : ℝ) + 1)) := by
            rw [one_div_mul_one_div]
          have hrew2 : ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) + 1)) = 1 := by
            push_cast; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
          rwa [hrew1, hrew2, Real.rpow_one] at h2
        have hq_le : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
          have hmul : q * d ≤ N := by dsimp only [d]; rw [Nat.mul_div_cancel' hqdvd]; exact Nat.sub_le N p
          exact_mod_cast hmul
        exact hq_ge.trans hq_le
      refine ⟨q, hqp, hqdvd, ?_, hle_pow⟩
      by_cases herr_c : ¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ l ∈ d.primeFactors, (l : ℝ) ≤ (Real.log (N : ℝ)) ^ B
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, herr_c⟩))
      · push Not at herr_c
        obtain ⟨hsq, hdδs, hlo_pf⟩ := herr_c
        by_cases hhi_c : ∃ l ∈ d.primeFactors, KcSieveInterior.zz ζ N < (l : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, hhi_c⟩))
        · push Not at hhi_c
          have hpf_card : d.primeFactors.card = r := by
            have hnd' := (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq
            rw [Nat.primeFactors, List.toFinset_card_of_nodup hnd', ← cardFactors_eq_length, hdcf]
          have hpf_U : d.primeFactors ∈ (U_primes ζ B N).powersetCard r := by
            refine Finset.mem_powersetCard.mpr ⟨fun l hl => ?_, hpf_card⟩
            have hlpr := Nat.prime_of_mem_primeFactors hl
            have hlnd : ¬ l ∣ N := fun hdiv => hlpr.ne_one (Nat.eq_one_of_dvd_coprimes hd_cop (Nat.dvd_of_mem_primeFactors hl) hdiv)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlpr.one_lt.le, Nat.le_floor (hhi_c l hl)⟩,
              hlpr, hexp_lam.symm ▸ hlo_pf l hl, hlnd⟩
          by_cases h3 : is3SepBlk θ B r N d.primeFactors
          · refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hsq, hdδs,
                Finset.mem_filter.mpr ⟨hpf_U, ?_⟩⟩))
            by_contra hgood
            obtain ⟨htyp, hom⟩ := good_3sep_typ_and_omega hr hθ_mono (by linarith) (by linarith) hpf_U h3 hgood
            rw [Nat.prod_primeFactors_of_squarefree hsq] at htyp hom
            have hd_leδd : (d : ℝ) ≤ (N : ℝ) ^ δd := hdδs.trans (Real.rpow_le_rpow_of_exponent_le hN1 hδs_le_δd)
            have hdM : d ∈ Munion θ B ζ δd r N := hCov d hd1 hd_leδd hd_cop hsq hpf_card
              (fun l hl => ⟨hexp_lam.symm ▸ hlo_pf l hl, hhi_c l hl⟩) htyp hom
            have hq_gt : (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / d : ℕ) : ℝ) := by
              have hback : (N - p) / d = q := Nat.div_eq_of_eq_mul_left hd1 (Nat.mul_div_cancel' hqdvd).symm
              rw [hback]
              have hdq : ((d : ℝ) * (q : ℝ)) = ((N - p : ℕ) : ℝ) := by
                rw [← Nat.cast_mul, mul_comm, Nat.mul_div_cancel' hqdvd]
              have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 + δd) < (d : ℝ) * (q : ℝ) := by linarith only [hlow.1, hgt, hdq]
              have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δd) := by
                rw [Real.rpow_add hN0]; exact mul_le_mul_of_nonneg_left hd_leδd (Real.rpow_nonneg hN0.le _)
              have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) < (q : ℝ) * (d : ℝ) := by linarith only [h1, h2, mul_comm (d : ℝ) (q : ℝ)]
              exact lt_of_mul_lt_mul_right h3 hdpos.le
            have hback_pr : ((N - p) / d).Prime := by
              rwa [Nat.div_eq_of_eq_mul_left hd1 (Nat.mul_div_cancel' hqdvd).symm]
            exact hPp d hdM ⟨Nat.div_dvd_of_dvd hqdvd, hback_pr, hq_gt⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hsq, hdδs, hNd_ge,
                Finset.mem_filter.mpr ⟨hpf_U, h3⟩⟩))
  have hDnon3_le := piJ_bad_Dnon3_le (δs := δs) hr hN0 hL0 hll0 hev hε hXe hSieve_e h3s
  have hDbad_le := piJ_bad_Dbad_le hN0 hL4 hll0 hB hδs_200 hτs hε hev
    hMbad_nn hM1_eq hMbad_close hδs_sieve hXm hSieve_m hocc hrhoT
  have hLow_H : 2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) ≤ (ε / 64) * Hval (r + 1) N := by
    refine hlow.2.trans ?_
    unfold Hval; simp only [Nat.add_sub_cancel]
    have hSge := Sval_ge_two_C2 N
    have h1 : (ε / 64) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        (ε / 64) * ((2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
    rw [h1]; gcongr
  have hunion_le : ∀ A B' : Finset ℕ,
      ∑ d ∈ A ∪ B', (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) ≤
      ∑ d ∈ A, (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) +
      ∑ d ∈ B', (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) := fun A B' => by
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B')
      (f := fun d => (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ))
    have hnn : 0 ≤ ∑ d ∈ A ∩ B', (((Finset.range N).filter (fun p => p.Prime ∧ d ∣ N - p ∧ ((N - p) / d).Prime)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hU1 := hunion_le (Dbad ∪ Dnon3) (Derr ∪ Dhi)
  have hU2 := hunion_le Dbad Dnon3
  have hU3 := hunion_le Derr Dhi
  have hHnn : 0 ≤ Hval (r + 1) N := by unfold Hval; simp only [Nat.add_sub_cancel]; have := Sval_pos N; positivity
  linarith

private theorem piJ_bad_low_ev (r : ℕ) {δd ε : ℝ} (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ∧
      2 * Real.log (N : ℝ) + ((N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 1) ≤
        (ε / 64) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 2 - δd by linarith)).bound one_pos
  have hL_big : ∀ᶠ N : ℕ in atTop, 64 * (Nat.factorial r : ℝ) / (ε * C2) + 2 ≤ Real.log (N : ℝ) :=
    hlog.eventually (eventually_ge_atTop _)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually hlo,
    hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (10 : ℕ), hL_big] with N hb hL4 hll1 hN10 hLb
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
    one_mul] at hb
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
  have hpow : (N : ℝ) ^ ((1 : ℝ) / 2 + δd) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hL0 3)]
    calc (N : ℝ) ^ ((1 : ℝ) / 2 + δd) * Real.log (N : ℝ) ^ 3
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δd) * (N : ℝ) ^ ((1 : ℝ) / 2 - δd) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  refine ⟨hpow, ?_⟩
  have hC2 := C2_pos
  have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ r := one_le_pow₀ hll1
  have h2L : 2 * Real.log (N : ℝ) + 1 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    have h1 : 2 * Real.log (N : ℝ) + 1 ≤ Real.log (N : ℝ) ^ 3 := by
      have hL2 : 16 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2 - δd) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δd) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega) (by linarith)
    exact h1.trans (hb.trans (h2.trans hpow))
  have h2div : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) ≤
      (ε / 64) * (2 * C2) * (N : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < (Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)]
    have h64 : 64 * (Nat.factorial r : ℝ) ≤ ε * C2 * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLb (show 0 ≤ ε * C2 by positivity)
      have hrew : ε * C2 * (64 * (Nat.factorial r : ℝ) / (ε * C2) + 2) = 64 * (Nat.factorial r : ℝ) + 2 * ε * C2 := by
        field_simp [hε.ne', hC2.ne']
      linarith [show 0 ≤ 2 * ε * C2 by positivity]
    have hrew : 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 3) * ((Nat.factorial r : ℝ) * Real.log (N : ℝ) ^ 2) =
        (2 * (Nat.factorial r : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
      field_simp [hL0.ne']
    rw [hrew, div_le_iff₀ hL0]
    nlinarith [hN0]
  have hmono : (ε / 64) * (2 * C2) * (N : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
      (ε / 64) * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    gcongr
  linarith

private theorem piJ_bad_sieve_const {ε M1 δs : ℝ} (hε : 0 < ε) (hM1 : 0 < M1)
    (hδs0 : 0 < δs) (hδs_200 : δs ≤ 1 / 200)
    (hδs_hi : δs ≤ ε / (1024 * (4 + ε / (256 * M1)) * M1)) :
    (4 + ε / (256 * M1)) / (1 - δs) ^ 2 ≤ 4 + ε / (128 * M1) := by
  let τ_s : ℝ := ε / (256 * M1)
  have h2 : 1 - 2 * δs ≤ (1 - δs) ^ 2 := by nlinarith [sq_nonneg δs]
  have hpos : 0 < (1 - δs) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_iff₀ hpos]
  have h3 : (4 + ε / (128 * M1)) * (1 - 2 * δs) ≤ (4 + ε / (128 * M1)) * (1 - δs) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 2 * δs * (4 + ε / (128 * M1)) ≤ ε / (256 * M1) := by
    have hA : 4 + ε / (128 * M1) ≤ 2 * (4 + τ_s) := by
      dsimp [τ_s]; linarith [show ε / (128 * M1) = 2 * (ε / (256 * M1)) by ring]
    have hB' : 2 * δs * (2 * (4 + τ_s)) ≤ 4 * (ε / (1024 * (4 + τ_s) * M1)) * (4 + τ_s) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδs_hi (by norm_num : (0 : ℝ) ≤ 2)) (show 0 ≤ 2 * (4 + τ_s) by positivity)
      linarith
    have hC' : 4 * (ε / (1024 * (4 + τ_s) * M1)) * (4 + τ_s) = ε / (256 * M1) := by
      field_simp [show (4 + τ_s) ≠ 0 by positivity, hM1.ne']; ring
    have hD' : 2 * δs * (4 + ε / (128 * M1)) ≤ 2 * δs * (2 * (4 + τ_s)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h5 : (4 + ε / (128 * M1)) - (4 + τ_s) = ε / (256 * M1) := by dsimp [τ_s]; ring
  nlinarith

private def MbadFn (r : ℕ) (θ : ℕ → ℝ) (ζ : ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if (∑ i : Fin r, v i) ≤ r ∧ isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (ζ - θ r) v
    else 0

/-- Two-linear-sieve upper bound on primes `p < N` with `Ω(N - p) = r + 1` NOT represented by `Munion`. -/
theorem piJ_upper_bad {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ₀ : ℝ, (1 : ℝ) / 2 ≤ ζ₀ ∧ ζ₀ < 1 ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ → ζ < 1 →
      ∀ B δd : ℝ, 12 ≤ B → 0 < δd → δd ≤ 1 / 200 →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          (((Finset.range N).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) = r + 1 ∧
              ∀ a' ∈ Munion θ B ζ δd r N, ¬ (a' ∣ N - p ∧ ((N - p) / a').Prime ∧
                (N : ℝ) ^ ((1 : ℝ) / 2) < (((N - p) / a' : ℕ) : ℝ)))).card : ℝ) ≤
            (4 * multinomBad r θ + ε / 8) * Hval (r + 1) N := by
  have hMbad_eq1 : MbadFn r θ 1 = multinomBad r θ := by
    unfold MbadFn multinomBad
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : isBadOcc r v
    · rw [ite_eq_left ⟨h.1, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hx => h hx.2), ite_eq_right h]
  have hcont : Continuous (MbadFn r θ) := by
    unfold MbadFn multinomTerm
    refine continuous_finset_sum_es _ _ fun v _ => ?_
    by_cases h : (∑ i : Fin r, v i) ≤ r ∧ isBadOcc r v
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  obtain ⟨δζ, hδζ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1)) (ε / 512) (by positivity)
  let K_hi : ℝ := (5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ) * (2 * (2 : ℝ) ^ (r - 1))
  have hKhi0 : 0 < K_hi := by positivity
  let gap_ζ : ℝ := min (min (δζ / 2) (1 / 4)) ((ε / 128) / K_hi)
  have hgap0 : 0 < gap_ζ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  let ζ₀ := max ((1 : ℝ) / 2) (1 - gap_ζ)
  refine ⟨ζ₀, le_max_left _ _, max_lt (by norm_num) (by linarith), fun ζ hζ₀ hζ1 B δd hB hδ0 hδhi => ?_⟩
  have hζlo : (1 : ℝ) / 2 ≤ ζ := (le_max_left _ _).trans hζ₀
  have h1mζ : 1 - ζ ≤ gap_ζ := by linarith [(le_max_right ((1 : ℝ) / 2) (1 - gap_ζ)).trans hζ₀]
  have hMbad_close : MbadFn r θ ζ ≤ multinomBad r θ + ε / 512 := by
    have hdist : dist ζ 1 < δζ := by
      rw [Real.dist_eq, abs_of_neg (by linarith : ζ - 1 < 0)]
      have : gap_ζ ≤ δζ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hb := hball hdist; rw [Real.dist_eq, hMbad_eq1] at hb
    linarith [(abs_lt.mp hb).2]
  have hMbad_nn : 0 ≤ MbadFn r θ ζ := by
    unfold MbadFn multinomTerm
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs with hv
    · have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
        by_cases h6 : (i : ℕ) < 6
        · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
        · by_cases heq : (i : ℕ) = 6
          · rw [heq, hθ0 6 (by norm_num), sub_zero]; exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
          · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hζθ : 0 ≤ ζ - θ r := by linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg hζθ _)
    · exact le_rfl
  have hhi_small : K_hi * (1 - ζ) ≤ (ε / 64) / 2 := by
    have h1 : 1 - ζ ≤ (ε / 128) / K_hi := h1mζ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hKhi0.le
    rw [mul_div_cancel₀ _ hKhi0.ne'] at h2; linarith
  -- Choose tight `δs` and `τ_s` relative to `MbadFn r θ ζ + 1`
  let M1 : ℝ := MbadFn r θ ζ + 1
  have hM1 : 1 ≤ M1 := by dsimp [M1]; linarith
  have hM1_pos : 0 < M1 := by linarith
  let τ_s : ℝ := ε / (256 * M1)
  let δs : ℝ := min δd (min (1 / 200) (ε / (1024 * (4 + τ_s) * M1)))
  have hδs0 : 0 < δs := lt_min hδ0 (lt_min (by norm_num) (by positivity))
  have hδs_le_δd : δs ≤ δd := min_le_left _ _
  have hδs_200 : δs ≤ 1 / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_sieve : (4 + τ_s) / (1 - δs) ^ 2 ≤ 4 + ε / (128 * M1) :=
    piJ_bad_sieve_const hε hM1_pos hδs0 hδs_200 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨X0_m, _, hSieve_m⟩ := two_linear_sieve_nat τ_s (by positivity)
  obtain ⟨X0_e, _, hSieve_e⟩ := two_linear_sieve_nat 1 one_pos
  obtain ⟨N_err, hErr⟩ := sieve_sum_universal_err_o (show 1 ≤ r by omega) (by linarith : 1 ≤ B) hδs0 (by linarith) (τ := ε / 64) (by positivity)
  obtain ⟨N_hi, hHi⟩ := sieve_sum_high_prime_le (show 1 ≤ r by omega) hζlo hζ1 (τ := ε / 64) (by positivity)
    (by convert hhi_small using 1; dsimp [K_hi]; ring)
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi (η := 1 / 4) (by norm_num) le_rfl
  have hocc_tend : Tendsto (fun N : ℕ => (Nat.factorial r : ℝ) * (∑ S ∈ ((U_primes ζ B N).powersetCard r).filter
      (fun S => isBadOcc r (fun i : Fin r => (S ∩ B_bucket θ B N (i : ℕ)).card)),
      ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) / (Real.log (Real.log (N : ℝ))) ^ r) atTop (nhds (MbadFn r θ ζ)) :=
    tendsto_powersetCard_occ_sum hr hθ0 hθ_pos hθ_lt hθ_mono (by linarith : 2 ≤ B) hζlo (isBadOcc r)
  have h3sep_tend := tendsto_non3Sep_zero hr hθ_pos hθ_lt (by linarith : 2 ≤ B) hζlo hζ1
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hrho_tend : Tendsto (fun N : ℕ => (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r) atTop (nhds 1) := by
    have hLB : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ B - 2) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < B)).comp hlog).atTop_add tendsto_const_nhds
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hLB)).pow r
    convert h1 using 1
    norm_num
  have hlow_ev := piJ_bad_low_ev r hδ0 hδhi hε
  let K_e : ℝ := 5 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  obtain ⟨N_L, hN_L⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨N_ll, hN_ll⟩ := eventually_atTop.mp (hll.eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N_Xm, hN_Xm⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 - δs by linarith)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X0_m))
  obtain ⟨N_Xe, hN_Xe⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X0_e))
  obtain ⟨N_low, hN_low⟩ := eventually_atTop.mp hlow_ev
  obtain ⟨N_occ, hN_occ⟩ := Metric.tendsto_atTop.mp hocc_tend (min (1 / 2) (ε / 512)) (by positivity)
  obtain ⟨N_3s, hN_3s⟩ := Metric.tendsto_atTop.mp h3sep_tend ((ε / 64) / (K_e * (Nat.factorial r : ℝ))) (by positivity)
  have hpos_rho : 0 < ε / (512 * (4 + ε / (128 * M1)) * M1) := by
    have h4 : 0 < 4 + ε / (128 * M1) := by linarith [div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 128) hM1_pos)]
    exact div_pos hε (mul_pos (mul_pos (by norm_num) h4) hM1_pos)
  obtain ⟨N_rho, hN_rho⟩ := Metric.tendsto_atTop.mp hrho_tend (ε / (512 * (4 + ε / (128 * M1)) * M1)) hpos_rho
  let N₀ := max (max (max N_err N_hi) (max N_mu 100))
    (max (max (max N_L N_ll) (max N_Xm N_Xe)) (max (max N_low N_occ) (max N_3s N_rho)))
  refine ⟨N₀, fun N hN hev => ?_⟩
  have h1 := (le_max_left _ _).trans hN
  have h2 := (le_max_right _ _).trans hN
  have h2a := (le_max_left _ _).trans h2
  have h2b := (le_max_right _ _).trans h2
  exact piJ_bad_step hr hθ_mono hB hδ0 hδs_le_δd hδs_200 (by positivity : 0 < τ_s) hε
    ((le_max_right N_mu 100).trans ((le_max_right _ _).trans h1)) hev
    (hN_L N ((le_max_left N_L N_ll).trans ((le_max_left _ _).trans h2a)))
    (hN_ll N ((le_max_right N_L N_ll).trans ((le_max_left _ _).trans h2a)))
    hMbad_nn rfl hMbad_close hδs_sieve
    (hN_Xm N ((le_max_left N_Xm N_Xe).trans ((le_max_right _ _).trans h2a)))
    (hN_Xe N ((le_max_right N_Xm N_Xe).trans ((le_max_right _ _).trans h2a)))
    hSieve_m hSieve_e
    (hN_low N ((le_max_left N_low N_occ).trans ((le_max_left _ _).trans h2b)))
    (hMu N ((le_max_left N_mu 100).trans ((le_max_right _ _).trans h1))).2.2.2.2.2
    (hErr N ((le_max_left N_err N_hi).trans ((le_max_left _ _).trans h1)) hev)
    (hHi N ((le_max_right N_err N_hi).trans ((le_max_left _ _).trans h1)) hev)
    (hN_occ N ((le_max_right N_low N_occ).trans ((le_max_left _ _).trans h2b)))
    (hN_3s N ((le_max_left N_3s N_rho).trans ((le_max_right _ _).trans h2b)))
    (hN_rho N ((le_max_right N_3s N_rho).trans ((le_max_right _ _).trans h2b)))

end

end KcOmegaBH
