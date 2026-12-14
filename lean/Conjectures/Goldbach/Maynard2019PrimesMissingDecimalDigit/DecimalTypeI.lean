import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalL1AndTypeI
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Type I Level of Distribution for Base-10 Restricted Digits (Maynard 2019)

Combines `DecimalDigitalFourier` (`F10_linfty_bound` and `card_digitSet10_mod_eq_fourier`)
with `DecimalL1AndTypeI` (`sum_F10_farey_dyadic_le`) to prove super-polynomial Type I
equidistribution in residue classes modulo `d` coprime to `10` up to `4 * D ^ 2 ≤ 10 ^ k`:
- Harmonic sum bound `harmonic_sum_le_log_add_one` and `log_ten_le_three`.
- Exact reduced-fraction rearrangement `sum_Ioo_div_eq_sum_divisors_coprime`.
- Small-denominator exponential decay (`sum_farey_small_le`) and dyadic Farey tail decay
  (`dyadic_farey_div_Q_le`, `sum_farey_tail_le`) via `(311/100)^2 ≤ 97/10`.
- Super-polynomial Farey decay `sum_farey_coprime10_decay` and unweighted Type I error bound
  `typeI_unweighted_error_le` for arbitrary residue choices `b : ℕ → ℤ`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Complex Finset

section BasicHelpers

/-- Elementary upper bound `Real.log 10 ≤ 3`. -/
lemma log_ten_le_three : Real.log 10 ≤ 3 := by
  have h10 : (10 : ℝ) ≤ Real.exp 3 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith
    have hpow : ((5 / 2 : ℝ) ^ 3) ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
    linarith
  have h := Real.log_le_log (by norm_num) h10
  rwa [Real.log_exp] at h

/-- Harmonic sum upper bound: `∑ m ∈ Icc 1 N, 1 / m ≤ log N + 1`. -/
lemma harmonic_sum_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [Real.log_one]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2pos.ne' hmpos.ne']
        have h1 : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            1 / ((m + 2 : ℕ) : ℝ) := by
          field_simp [hm2pos.ne']; push_cast; ring
        have h2 := Real.log_le_sub_one_of_pos (div_pos hmpos hm2pos)
        have h3 : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
            -Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hmpos.ne' hm2pos.ne', Real.log_div hm2pos.ne' hmpos.ne']; ring
        linarith
      linarith

/-- Union upper bound for sums of nonnegative functions on `Finset`. -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- BiUnion upper bound for sums of nonnegative functions on `Finset`. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) hf]

/-- Elementary bound: for `n : ℕ` and `x > 0`, `exp (-x) ≤ (n ! : ℝ) / x ^ n`. -/
lemma exp_neg_le_factorial_div_pow (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (n.factorial : ℝ) / x ^ n := by
  have hpow_le : x ^ n / (n.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx.le n
  have h1 : x ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
    rw [div_le_iff₀ (by positivity)] at hpow_le
    linarith
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  calc (Real.exp x)⁻¹ * x ^ n
      ≤ (Real.exp x)⁻¹ * ((n.factorial : ℝ) * Real.exp x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (n.factorial : ℝ) := by field_simp [(Real.exp_pos x).ne']

/-- For any `c > 0` and `B : ℕ`, there exists `L₀ ≥ 1` such that for all `L ≥ L₀`,
`exp (-c * L) ≤ 1 / (L : ℝ) ^ B`. -/
lemma exp_neg_linear_le_inv_pow {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → Real.exp (-c * (L : ℝ)) ≤ 1 / ((L : ℝ) ^ B) := by
  set n := B + 1
  set L₀ := max 1 (⌈((n.factorial : ℝ) / c ^ n)⌉₊ + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hcL : 0 < c * (L : ℝ) := mul_pos hc hLpos
  have hexp := exp_neg_le_factorial_div_pow n hcL
  have hrew : -c * (L : ℝ) = -(c * (L : ℝ)) := by ring
  rw [hrew]
  refine le_trans hexp ?_
  have hL_ge : (n.factorial : ℝ) / c ^ n ≤ (L : ℝ) := by
    have h1 : (n.factorial : ℝ) / c ^ n ≤ (⌈(n.factorial : ℝ) / c ^ n⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(n.factorial : ℝ) / c ^ n⌉₊ : ℝ) ≤ (L₀ : ℝ) := by
      have : ⌈(n.factorial : ℝ) / c ^ n⌉₊ ≤ L₀ := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    have h3 : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hL_mul : (n.factorial : ℝ) ≤ c ^ n * (L : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hL_ge
    linarith
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow_eq : (L : ℝ) ^ n = (L : ℝ) * (L : ℝ) ^ B := by
    simp only [n, pow_succ']
  rw [hpow_eq]
  calc (n.factorial : ℝ) * (L : ℝ) ^ B
      ≤ (c ^ n * (L : ℝ)) * (L : ℝ) ^ B := mul_le_mul_of_nonneg_right hL_mul (by positivity)
    _ = c ^ n * ((L : ℝ) * (L : ℝ) ^ B) := by ring

end BasicHelpers

section ReducedFractionAndDiscrepancy

/-- Discrepancy of `digitSet10 a₀ k` in the residue class `b (mod d)`. -/
noncomputable def typeIDisc (a₀ k d : ℕ) (b : ℤ) : ℝ :=
  |(((digitSet10 a₀ k).filter (fun n : ℕ => (d : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
    (9 : ℝ) ^ k / (d : ℝ)|

/-- Fourier upper bound on `typeIDisc a₀ k d b` for any `d ≥ 1`. -/
lemma typeIDisc_le_sum_F10 {a₀ k d : ℕ} (ha₀ : a₀ < 10) (hd : 0 < d) (b : ℤ) :
    typeIDisc a₀ k d b ≤
      ((9 : ℝ) ^ k / (d : ℝ)) * ∑ r ∈ Finset.Ioo 0 d, F10 a₀ k ((r : ℝ) / (d : ℝ)) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf := card_digitSet10_mod_eq_fourier (a₀ := a₀) (k := k) hd b
  have hsplit : Finset.range d = insert 0 (Finset.Ioo 0 d) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hf
  have h0 : e (-b * ((0 : ℕ) : ℝ) / (d : ℝ)) * digitSum10 a₀ k (((0 : ℕ) : ℝ) / (d : ℝ)) =
      ((9 : ℂ) ^ k) := by
    simp only [Nat.cast_zero, mul_zero, zero_div, e_zero, one_mul, digitSum10_zero_arg ha₀ k]
  rw [h0, mul_add] at hf
  set diffR : ℝ :=
    (((digitSet10 a₀ k).filter (fun n : ℕ => (d : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
      (9 : ℝ) ^ k / (d : ℝ)
  have hdiff : (diffR : ℂ) =
      (1 / (d : ℂ)) *
        ∑ r ∈ Finset.Ioo 0 d, e (-b * (r : ℝ) / (d : ℝ)) * digitSum10 a₀ k ((r : ℝ) / (d : ℝ)) := by
    simp only [diffR, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination hf
  unfold typeIDisc
  change |diffR| ≤ _
  have hnorm_eq : |diffR| = ‖(diffR : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  calc (d : ℝ)⁻¹ *
        ‖∑ r ∈ Finset.Ioo 0 d,
            e (-b * (r : ℝ) / (d : ℝ)) * digitSum10 a₀ k ((r : ℝ) / (d : ℝ))‖
      ≤ (d : ℝ)⁻¹ *
          ∑ r ∈ Finset.Ioo 0 d,
            ‖e (-b * (r : ℝ) / (d : ℝ)) * digitSum10 a₀ k ((r : ℝ) / (d : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (d : ℝ)⁻¹ * ∑ r ∈ Finset.Ioo 0 d, (9 : ℝ) ^ k * F10 a₀ k ((r : ℝ) / (d : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [norm_mul, norm_e, one_mul]
        unfold F10
        have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
        field_simp [h9pos.ne']
    _ = ((9 : ℝ) ^ k / (d : ℝ)) * ∑ r ∈ Finset.Ioo 0 d, F10 a₀ k ((r : ℝ) / (d : ℝ)) := by
        rw [← Finset.mul_sum]; ring

/-- Exact reduced-fraction rearrangement: for `d ≥ 1`,
`∑_{0 < r < d} f (r / d) = ∑_{q ∣ d, 1 < q} ∑_{0 < a < q, (a, q) = 1} f (a / q)`. -/
lemma sum_Ioo_div_eq_sum_divisors_coprime {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) :
    ∑ r ∈ Finset.Ioo 0 d, f ((r : ℝ) / (d : ℝ)) =
      ∑ q ∈ d.divisors.filter (fun q => 1 < q),
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q), f ((a : ℝ) / (q : ℝ)) := by
  set S : Finset (ℕ × ℕ) :=
    (d.divisors.filter (fun q => 1 < q)).biUnion
      (fun q => ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))
  have hR : ∑ q ∈ d.divisors.filter (fun q => 1 < q),
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q), f ((a : ℝ) / (q : ℝ)) =
      ∑ p ∈ S, f ((p.2 : ℝ) / (p.1 : ℝ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      exact (Prod.mk.inj heq).2
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hR]
  refine Finset.sum_nbij (fun r => (d / Nat.gcd r d, r / Nat.gcd r d)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Ioo] at hr
    set g := Nat.gcd r d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hr.1
    have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r d
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right r d
    have hq_dvd : d / g ∣ d := Nat.div_dvd_of_dvd hg_dvd_d
    have ha_lt_q : r / g < d / g := by
      have h1 : g * (r / g) = r := Nat.mul_div_cancel' hg_dvd_r
      have h2 : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
      nlinarith
    have ha_pos : 0 < r / g := by
      have h1 : g * (r / g) = r := Nat.mul_div_cancel' hg_dvd_r
      nlinarith
    have hq_gt1 : 1 < d / g := by omega
    have hcop : Nat.Coprime (r / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    refine Finset.mem_biUnion.mpr ⟨d / g, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hq_dvd, hd.ne'⟩, hq_gt1⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨r / g, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨ha_pos, ha_lt_q⟩, hcop⟩, rfl⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ioo] at hr₁ hr₂
    have hqeq : d / Nat.gcd r₁ d = d / Nat.gcd r₂ d := (Prod.mk.inj heq).1
    have haeq : r₁ / Nat.gcd r₁ d = r₂ / Nat.gcd r₂ d := (Prod.mk.inj heq).2
    have hq1_pos : 0 < d / Nat.gcd r₁ d := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ d)
      nlinarith
    have hg_eq : Nat.gcd r₁ d = Nat.gcd r₂ d := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ d)
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₂ d)
      rw [hqeq] at h1
      have hmul : Nat.gcd r₁ d * (d / Nat.gcd r₂ d) = Nat.gcd r₂ d * (d / Nat.gcd r₂ d) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right (hqeq ▸ hq1_pos) hmul
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ d)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ d)
    rw [← h1, ← h2, haeq, hg_eq]
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨a, ha, rfl⟩
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioo] at hq ha
    rcases hq.1.1 with ⟨m, hm⟩
    have hm_pos : 0 < m := by nlinarith
    have hr_mem : a * m ∈ (Finset.Ioo 0 d : Set ℕ) := by
      simp only [Finset.mem_coe, Finset.mem_Ioo]
      refine ⟨Nat.mul_pos ha.1.1 hm_pos, ?_⟩
      rw [hm]
      exact Nat.mul_lt_mul_of_pos_right ha.1.2 hm_pos
    refine ⟨a * m, hr_mem, ?_⟩
    have hgcd : Nat.gcd (a * m) d = m := by
      rw [hm, Nat.gcd_mul_right, ha.2.gcd_eq_one, one_mul]
    dsimp only
    rw [hgcd, hm, Nat.mul_div_cancel _ hm_pos, Nat.mul_div_cancel _ hm_pos]
  · intro r hr
    simp only [Finset.mem_Ioo] at hr
    set g := Nat.gcd r d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hr.1
    have h1 : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left r d)).symm
    have h2 : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right r d)).symm
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    congr 1
    rw [h1, h2, mul_div_mul_left _ _ hgR]

end ReducedFractionAndDiscrepancy

section DyadicTailAndSmallDenom

/-- Key elementary inequality `(311 / 100) ^ 2 ≤ 97 / 10`. -/
lemma sq_311_div_100_le : ((311 / 100 : ℝ)) ^ 2 ≤ 97 / 10 := by norm_num

/-- For a single dyadic block `Q < q ≤ 2 Q` with `10 ^ L ≤ Q` and `4 * Q ^ 2 ≤ 10 ^ k`,
`(1 / Q) * ∑_{Q < q ≤ 2Q} ∑_{(a,q)=1} F10 a₀ k (a / q) ≤ 28 * (4 + 3 * k) * (97 / 100) ^ L`. -/
lemma dyadic_farey_div_Q_le {a₀ k Q L : ℕ} (ha₀ : a₀ < 10)
    (hQL : 10 ^ L ≤ Q) (hQk : 4 * Q ^ 2 ≤ 10 ^ k) :
    (1 / (Q : ℝ)) *
      ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L := by
  have hQ1 : 1 ≤ Q := le_trans (Nat.one_le_pow L 10 (by norm_num)) hQL
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hex : ∃ n : ℕ, 4 * Q ^ 2 ≤ 10 ^ n := ⟨k, hQk⟩
  set k₁ := Nat.find hex
  have hk₁_spec : 4 * Q ^ 2 ≤ 10 ^ k₁ := Nat.find_spec hex
  have hk₁_le_k : k₁ ≤ k := Nat.find_min' hex hQk
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, pow_zero] at hk₁_spec
    nlinarith
  have hk₁_upper : 10 ^ k₁ < 40 * Q ^ 2 := by
    have hprev : ¬ (4 * Q ^ 2 ≤ 10 ^ (k₁ - 1)) := Nat.find_min hex (by omega)
    have hlt : 10 ^ (k₁ - 1) < 4 * Q ^ 2 := Nat.lt_of_not_ge hprev
    have hpow : 10 ^ k₁ = 10 * 10 ^ (k₁ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk₁_pos, pow_succ']
    omega
  have h2L_le_k₁ : 2 * L ≤ k₁ := by
    have h1 : 10 ^ (2 * L) < 10 ^ k₁ := by
      have hsq : (10 ^ L) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQL 2
      rw [← pow_mul, mul_comm L 2] at hsq
      have hpos : 0 < 10 ^ (2 * L) := by positivity
      omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp h1)
  set m := k₁ / 2
  set r := k₁ % 2
  have hm_ge_L : L ≤ m := by omega
  have hk₁_eq : k₁ = 2 * m + r := by omega
  have hr_le1 : r ≤ 1 := by omega
  have h311_bound : (311 / 100 : ℝ) ^ k₁ ≤ 4 * (97 / 100 : ℝ) ^ m * (10 : ℝ) ^ m := by
    rw [hk₁_eq, pow_add, pow_mul]
    have h1 : (311 / 100 : ℝ) ^ r ≤ 4 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le1 with hr0 | hr1
      · rw [hr0]; norm_num
      · rw [hr1]; norm_num
    have h2 : ((311 / 100 : ℝ) ^ 2) ^ m ≤ (97 / 10 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) sq_311_div_100_le m
    have h3 : (97 / 10 : ℝ) ^ m = (97 / 100 : ℝ) ^ m * (10 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    calc ((311 / 100 : ℝ) ^ 2) ^ m * (311 / 100 : ℝ) ^ r
        ≤ (97 / 10 : ℝ) ^ m * 4 := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (97 / 100 : ℝ) ^ m * (10 : ℝ) ^ m := by rw [h3]; ring
  have h10m_le : (10 : ℝ) ^ m ≤ 7 * (Q : ℝ) := by
    have hnat : (10 ^ m) ^ 2 ≤ (7 * Q) ^ 2 := by
      have h2m_le : 2 * m ≤ k₁ := by omega
      have h1 : (10 ^ m) ^ 2 = 10 ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
      have h2 : 10 ^ (2 * m) ≤ 10 ^ k₁ := Nat.pow_le_pow_right (by norm_num) h2m_le
      nlinarith
    exact_mod_cast (show 10 ^ m ≤ 7 * Q by nlinarith)
  have h97_le : (97 / 100 : ℝ) ^ m ≤ (97 / 100 : ℝ) ^ L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge_L
  have hfarey := sum_F10_farey_dyadic_le (a₀ := a₀) (k := k) (k₁ := k₁) (Q := Q)
    ha₀ hQ1 hk₁_spec hk₁_le_k
  have hk₁_real : (4 + 3 * (k₁ : ℝ)) ≤ 4 + 3 * (k : ℝ) := by
    have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁_le_k
    linarith
  calc (1 / (Q : ℝ)) *
        ∑ q ∈ Finset.Ioc Q (2 * Q),
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ (1 / (Q : ℝ)) * ((4 + 3 * (k₁ : ℝ)) * (311 / 100 : ℝ) ^ k₁) :=
        mul_le_mul_of_nonneg_left hfarey (by positivity)
    _ ≤ (1 / (Q : ℝ)) * ((4 + 3 * (k : ℝ)) * (4 * (97 / 100 : ℝ) ^ m * (10 : ℝ) ^ m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hk₁_real h311_bound (by positivity) (by positivity)
    _ ≤ (1 / (Q : ℝ)) * ((4 + 3 * (k : ℝ)) * (4 * (97 / 100 : ℝ) ^ L * (7 * (Q : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        have hmul : (97 / 100 : ℝ) ^ m * (10 : ℝ) ^ m ≤ (97 / 100 : ℝ) ^ L * (7 * (Q : ℝ)) :=
          mul_le_mul h97_le h10m_le (by positivity) (by positivity)
        linarith
    _ = 28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L := by
        field_simp [hQpos.ne']
        ring

/-- Covering `(Q₀, D]` by at most `4 * k + 1` dyadic blocks `(2^j * Q₀, 2^(j+1) * Q₀]`
when `10 ^ L ≤ Q₀` and `4 * D ^ 2 ≤ 10 ^ k`. -/
lemma sum_farey_tail_le {a₀ k Q₀ D L : ℕ} (ha₀ : a₀ < 10)
    (hQL : 10 ^ L ≤ Q₀) (hDk : 4 * D ^ 2 ≤ 10 ^ k) :
    ∑ q ∈ Finset.Ioc Q₀ D,
      (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
  have hQ0_pos : 1 ≤ Q₀ := le_trans (Nat.one_le_pow L 10 (by norm_num)) hQL
  by_cases hD_le : D ≤ Q₀
  · have hemp : Finset.Ioc Q₀ D = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hQ0_lt_D : Q₀ < D := Nat.lt_of_not_ge hD_le
    have h2pow : D ≤ 2 ^ (4 * k) * Q₀ := by
      have h1 : D ^ 2 ≤ 10 ^ k := by omega
      have h2 : 10 ^ k ≤ (2 ^ 4) ^ k := Nat.pow_le_pow_left (by norm_num) k
      have h3 : (2 ^ 4) ^ k = 2 ^ (4 * k) := by rw [← pow_mul]
      have h4 : D ≤ D ^ 2 := Nat.le_self_pow (n := 2) (by norm_num) D
      have h5 : D ≤ 2 ^ (4 * k) := le_trans h4 (le_trans h1 (h3 ▸ h2))
      nlinarith
    have hexJ : ∃ J : ℕ, D ≤ 2 ^ J * Q₀ := ⟨4 * k, h2pow⟩
    set J := Nat.find hexJ
    have hJ_spec : D ≤ 2 ^ J * Q₀ := Nat.find_spec hexJ
    have hJ_le : J ≤ 4 * k := Nat.find_min' hexJ h2pow
    have hcover : Finset.Ioc Q₀ D ⊆
        (Finset.range J).biUnion (fun j => Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀))) := by
      intro q hq
      simp only [Finset.mem_Ioc] at hq
      have hex_j : ∃ j : ℕ, q ≤ 2 ^ (j + 1) * Q₀ := ⟨J, le_trans hq.2 (le_trans hJ_spec
        (Nat.mul_le_mul_right Q₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))))⟩
      set j := Nat.find hex_j
      have hj_spec : q ≤ 2 ^ (j + 1) * Q₀ := Nat.find_spec hex_j
      have hj_lt_J : j < J := by
        by_contra hge
        by_cases hJ0 : J = 0
        · rw [hJ0, pow_zero, one_mul] at hJ_spec
          omega
        · have hprev : ¬ (q ≤ 2 ^ ((J - 1) + 1) * Q₀) := Nat.find_min hex_j (by omega)
          have heq : (J - 1) + 1 = J := by omega
          rw [heq] at hprev
          exact hprev (le_trans hq.2 hJ_spec)
      have hq_gt : 2 ^ j * Q₀ < q := by
        by_cases hj0 : j = 0
        · rw [hj0]; simpa using hq.1
        · have hprev : ¬ (q ≤ 2 ^ ((j - 1) + 1) * Q₀) := Nat.find_min hex_j (by omega)
          have heq : (j - 1) + 1 = j := by omega
          rw [heq] at hprev
          omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_J, Finset.mem_Ioc.mpr ⟨hq_gt, ?_⟩⟩
      have heq : 2 * (2 ^ j * Q₀) = 2 ^ (j + 1) * Q₀ := by rw [pow_succ']; ring
      omega
    have hnonneg : ∀ q : ℕ,
        0 ≤ (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ)) := fun q =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
    calc ∑ q ∈ Finset.Ioc Q₀ D,
          (1 / (q : ℝ)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))
        ≤ ∑ q ∈ (Finset.range J).biUnion
            (fun j => Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀))),
            (1 / (q : ℝ)) *
              ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                F10 a₀ k ((a : ℝ) / (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q _ _ => hnonneg q)
      _ ≤ ∑ j ∈ Finset.range J,
            ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)),
              (1 / (q : ℝ)) *
                ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                  F10 a₀ k ((a : ℝ) / (q : ℝ)) :=
          sum_biUnion_le_of_nonneg _ _ hnonneg
      _ ≤ ∑ _j ∈ Finset.range J, (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : j < J := Finset.mem_range.mp hj
          have hQj_lt_D : 2 ^ j * Q₀ < D := by
            have hnot : ¬ (D ≤ 2 ^ j * Q₀) := Nat.find_min hexJ hj_lt
            omega
          have hQj_pos : (0 : ℝ) < ((2 ^ j * Q₀ : ℕ) : ℝ) := by
            have : 1 ≤ 2 ^ j * Q₀ := Nat.mul_pos (by positivity) hQ0_pos
            exact_mod_cast this
          have hstep1 :
              ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)),
                (1 / (q : ℝ)) *
                  ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                    F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
              (1 / ((2 ^ j * Q₀ : ℕ) : ℝ)) *
                ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)),
                  ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                    F10 a₀ k ((a : ℝ) / (q : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun q hq => ?_)
            have hq_gt : 2 ^ j * Q₀ < q := (Finset.mem_Ioc.mp hq).1
            have hinv : (1 : ℝ) / (q : ℝ) ≤ 1 / ((2 ^ j * Q₀ : ℕ) : ℝ) :=
              one_div_le_one_div_of_le hQj_pos (by exact_mod_cast le_of_lt hq_gt)
            exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
          have hQjL : 10 ^ L ≤ 2 ^ j * Q₀ := by
            have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
            nlinarith
          have hQjk : 4 * (2 ^ j * Q₀) ^ 2 ≤ 10 ^ k := by
            have hsq : (2 ^ j * Q₀) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (le_of_lt hQj_lt_D) 2
            omega
          exact le_trans hstep1 (dyadic_farey_div_Q_le ha₀ hQjL hQjk)
      _ = (J : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show J ≤ 4 * k + 1 by omega)

/-- Small-denominator exponential decay for coprime-to-10 moduli `1 < q ≤ 10 ^ L`
when `L ≤ k / 3`. -/
lemma sum_farey_small_le {a₀ k L : ℕ} (ha₀ : a₀ < 10) (hLk : L ≤ k / 3) :
    ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
      (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
  have hterm : ∀ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
      (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    rcases hq with ⟨⟨hq1, hqL⟩, hcop10⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hinner :
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
        (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
      have hpt : ∀ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
            Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Ioo] at ha
        have hbound := F10_linfty_bound (a₀ := a₀) (k := k) (q₁ := q) (q₂ := 1)
          (a := (a : ℤ)) (η := 0) ha₀ hq1 (by norm_num) hcop10
          (by simpa [mul_one, Int.gcd_natCast_natCast] using ha.2.gcd_eq_one)
          (by
            rw [mul_one]
            have hle : q ≤ 10 ^ (k / 3) := le_trans hqL (Nat.pow_le_pow_right (by norm_num) hLk)
            exact_mod_cast hle)
          (by simp) L (by simp; exact_mod_cast hqL)
        simpa [mul_one, add_zero] using hbound
      calc ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
          ≤ ∑ _a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
              Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hcard : ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).card ≤ q := by
              calc ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).card
                  ≤ (Finset.Ioo 0 q).card := Finset.card_filter_le _ _
                _ ≤ (Finset.range q).card := Finset.card_le_card (fun x hx =>
                    Finset.mem_range.mpr (Finset.mem_Ioo.mp hx).2)
                _ = q := Finset.card_range q
            exact_mod_cast hcard
    calc (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
        ≤ (1 / (q : ℝ)) * ((q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
          field_simp [hq_pos.ne']
  calc ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
        (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ ∑ _q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) :=
        Finset.sum_le_sum hterm
    _ = ((((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card : ℝ)) *
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hcard : ((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card ≤ 10 ^ L := by
          calc ((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card
              ≤ (Finset.Ioc 1 (10 ^ L)).card := Finset.card_filter_le _ _
            _ ≤ 10 ^ L := by simp [Nat.card_Ioc]
        exact_mod_cast hcard

/-- Combined Farey sum bound over all `1 < q ≤ D` with `Nat.Coprime q 10` for any split `L ≤ k / 3`
and `4 * D ^ 2 ≤ 10 ^ k`. -/
theorem sum_farey_coprime10_le {a₀ k D L : ℕ} (ha₀ : a₀ < 10)
    (hLk : L ≤ k / 3) (hDk : 4 * D ^ 2 ≤ 10 ^ k) :
    ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
      (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) +
      ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
  have hnonneg : ∀ q : ℕ,
      0 ≤ (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
  have hsub : (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10) ⊆
      ((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)) ∪
        Finset.Ioc (10 ^ L) D := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union] at hq ⊢
    by_cases hle : q ≤ 10 ^ L
    · exact Or.inl ⟨⟨hq.1.1, hle⟩, hq.2⟩
    · exact Or.inr ⟨by omega, hq.1.2⟩
  calc ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
        (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ ∑ q ∈ ((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)) ∪
            Finset.Ioc (10 ^ L) D,
          (1 / (q : ℝ)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hnonneg q)
    _ ≤ (∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          (1 / (q : ℝ)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))) +
        (∑ q ∈ Finset.Ioc (10 ^ L) D,
          (1 / (q : ℝ)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))) :=
        sum_union_le_of_nonneg _ _ hnonneg
    _ ≤ (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) +
        ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := by
        exact add_le_add (sum_farey_small_le ha₀ hLk) (sum_farey_tail_le ha₀ le_rfl hDk)

end DyadicTailAndSmallDenom

section SuperPolynomialDecayAndTypeI

/-- Key super-polynomial decay of the combined Farey sum over coprime-to-10 moduli `1 < q ≤ D`:
for every `A : ℕ` and `C_pref > 0`, there exists `k₀ ≥ 1` such that for all `k ≥ k₀` and
all `D` with `4 * D ^ 2 ≤ 10 ^ k`,
`∑_{1 < q ≤ D, (q, 10) = 1} (1 / q) * ∑_{(a, q) = 1} F10 a₀ k (a / q) ≤ 1 / (C_pref * k ^ A)`. -/
theorem sum_farey_coprime10_decay {a₀ : ℕ} (ha₀ : a₀ < 10) (A : ℕ) {C_pref : ℝ} (hC : 0 < C_pref) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k D : ℕ, k₀ ≤ k → 4 * D ^ 2 ≤ 10 ^ k →
      ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
        (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
        1 / (C_pref * (k : ℝ) ^ A) := by
  set B : ℕ := 6 * A + 15
  obtain ⟨L_exp, _, hL_exp⟩ := exp_neg_linear_le_inv_pow (c := 1 / 50) (by norm_num) B
  set L_min : ℕ := max L_exp (max 100 (⌈C_pref⌉₊ + 1))
  set k₀ : ℕ := max 1000000000 (25000000 * (L_min + 1) ^ 2 + 25000000)
  refine ⟨k₀, by omega, fun k D hk hDk => ?_⟩
  set L : ℕ := Nat.sqrt (k / 25000000)
  have hL_ge_min : L_min ≤ L := by
    have hk_div : (L_min + 1) ^ 2 ≤ k / 25000000 := by
      have hk1 : 25000000 * (L_min + 1) ^ 2 ≤ k := by omega
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have h1 : L_min + 1 ≤ L := Nat.le_sqrt'.mpr (by simpa [sq] using hk_div)
    omega
  have hL_ge_100 : 100 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge_min
  have hL_ge_exp : L_exp ≤ L := le_trans (le_max_left _ _) hL_ge_min
  have hL_ge_C : C_pref ≤ (L : ℝ) := by
    have h1 : C_pref ≤ (⌈C_pref⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈C_pref⌉₊ ≤ L := le_trans (Nat.le_succ _)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge_min)
    have h3 : (⌈C_pref⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
    linarith
  have hL_sq_le : 25000000 * L ^ 2 ≤ k := by
    have h1 : L * L ≤ k / 25000000 := Nat.sqrt_le (k / 25000000)
    have h2 : (k / 25000000) * 25000000 ≤ k := Nat.div_mul_le_self k 25000000
    nlinarith
  have hk_le_L_sq : k ≤ 25000000 * (L + 1) ^ 2 + 25000000 := by
    have h1 : k / 25000000 < (L + 1) * (L + 1) := Nat.lt_succ_sqrt (k / 25000000)
    have h2 : k < (k / 25000000 + 1) * 25000000 := by omega
    nlinarith
  have hLk : L ≤ k / 3 := by
    have h3L : 3 * L ≤ k := by nlinarith
    omega
  have hcomb := sum_farey_coprime10_le ha₀ hLk hDk
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_real_100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_100
  have hpart1 :
      (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) ≤
        Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) := by
    have h10L : (10 : ℝ) ^ L ≤ Real.exp (3 * (L : ℝ)) := by
      have hrew : (10 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 10) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      rw [hrew]
      exact Real.exp_le_exp.mpr (by nlinarith [log_ten_le_three])
    have hdiv_ge : 6400000 * L ≤ (k / 3) / (L + 1) := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h1 : 19200000 * L * (L + 1) + 3 ≤ 25000000 * L ^ 2 := by nlinarith
      have h2 : 3 * (6400000 * L * (L + 1)) = 19200000 * L * (L + 1) := by ring
      omega
    have hdiv_geR : (8 : ℝ) * (L : ℝ) ≤ (((k / 3) / (L + 1) : ℕ) : ℝ) / 800000 := by
      have h1 : (6400000 * L : ℝ) ≤ (((k / 3) / (L + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      linarith
    calc (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))
        ≤ Real.exp (3 * (L : ℝ)) * Real.exp (-(8 * (L : ℝ))) :=
          mul_le_mul h10L (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-5 * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h97_exp : (97 / 100 : ℝ) ^ L ≤ Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) := by
    have hbase : (97 / 100 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
    calc (97 / 100 : ℝ) ^ L
        ≤ (Real.exp (-(1 / 50 : ℝ))) ^ L := pow_le_pow_left₀ (by norm_num) hbase L
      _ = Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_inv : Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) ≤ 1 / (L : ℝ) ^ B := hL_exp L hL_ge_exp
  have hk_le_L6 : (k : ℝ) ≤ (L : ℝ) ^ 6 := by
    have hL4 : 75000000 ≤ L ^ 4 :=
      le_trans (by norm_num : 75000000 ≤ 100 ^ 4) (Nat.pow_le_pow_left hL_ge_100 4)
    have h1 : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by
      have hsq : ∀ n : ℕ, 100 ≤ n → (n + 1) ^ 2 ≤ 2 * n ^ 2 := fun n hn => by nlinarith
      exact hsq L hL_ge_100
    have h2 : k ≤ 75000000 * L ^ 2 := by
      have ha : 25000000 * (L + 1) ^ 2 ≤ 50000000 * L ^ 2 := by
        calc 25000000 * (L + 1) ^ 2 ≤ 25000000 * (2 * L ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 50000000 * L ^ 2 := by ring
      have hb : 25000000 ≤ 25000000 * L ^ 2 := by
        have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
        exact Nat.le_mul_of_pos_right 25000000 hL2
      omega
    have h3 : 75000000 * L ^ 2 ≤ L ^ 4 * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) hL4
    have h4 : L ^ 4 * L ^ 2 = L ^ 6 := by ring
    exact_mod_cast (le_trans h2 (le_trans h3 (le_of_eq h4)))
  have hfactor_le : 1 + ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ))) ≤ (L : ℝ) ^ 14 := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h1 : ((4 * k + 1 : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by push_cast; linarith
    have h2 : 28 * (4 + 3 * (k : ℝ)) ≤ 196 * (k : ℝ) := by linarith
    have h3 : 1 + ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ))) ≤ 1000 * (k : ℝ) ^ 2 := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        simpa using pow_le_pow_left₀ (by norm_num) hk_ge1 2
      have hmul_eq : 5 * (k : ℝ) * (196 * (k : ℝ)) = 980 * (k : ℝ) ^ 2 := by ring
      linarith
    have hL2 : (1000 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h100sq : (100 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hL_real_100 2
      linarith
    have hk2 : (k : ℝ) ^ 2 ≤ ((L : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hk_le_L6 2
    calc 1 + ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)))
        ≤ 1000 * (k : ℝ) ^ 2 := h3
      _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 6) ^ 2 := mul_le_mul hL2 hk2 (by positivity) (by positivity)
      _ = (L : ℝ) ^ 14 := by ring
  have hkA_le : (k : ℝ) ^ A ≤ (L : ℝ) ^ (6 * A) := by
    calc (k : ℝ) ^ A ≤ ((L : ℝ) ^ 6) ^ A := pow_le_pow_left₀ (by positivity) hk_le_L6 A
      _ = (L : ℝ) ^ (6 * A) := by rw [← pow_mul]
  have hCL_le : C_pref * (k : ℝ) ^ A ≤ (L : ℝ) ^ (6 * A + 1) := by
    calc C_pref * (k : ℝ) ^ A
        ≤ (L : ℝ) * (L : ℝ) ^ (6 * A) := mul_le_mul hL_ge_C hkA_le (by positivity) (by positivity)
      _ = (L : ℝ) ^ (6 * A + 1) := by rw [pow_succ']
  calc ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
        (1 / (q : ℝ)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) +
          ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * (97 / 100 : ℝ) ^ L) := hcomb
    _ ≤ Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) +
          ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)) * Real.exp (-(1 / 50 : ℝ) * (L : ℝ))) := by
        exact add_le_add hpart1
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h97_exp (by positivity)) (by positivity))
    _ = (1 + ((4 * k + 1 : ℕ) : ℝ) * (28 * (4 + 3 * (k : ℝ)))) *
          Real.exp (-(1 / 50 : ℝ) * (L : ℝ)) := by ring
    _ ≤ (L : ℝ) ^ 14 * (1 / (L : ℝ) ^ B) :=
        mul_le_mul hfactor_le hexp_inv (Real.exp_pos _).le (by positivity)
    _ = 1 / (L : ℝ) ^ (6 * A + 1) := by
        have hB : (L : ℝ) ^ B = (L : ℝ) ^ 14 * (L : ℝ) ^ (6 * A + 1) := by
          simp only [B, ← pow_add]; congr 1; omega
        rw [hB]
        field_simp [hLpos.ne']
    _ ≤ 1 / (C_pref * (k : ℝ) ^ A) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        exact one_div_le_one_div_of_le (by positivity) hCL_le

/-- Unweighted Type I level of distribution for `digitSet10 a₀ k` in arbitrary residue classes
`b d (mod d)` for `d ≤ D` coprime to `10`, valid up to `4 * D ^ 2 ≤ 10 ^ k`. -/
theorem typeI_unweighted_error_le {a₀ : ℕ} (ha₀ : a₀ < 10) (A : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k D : ℕ, k₀ ≤ k → 1 ≤ D → 4 * D ^ 2 ≤ 10 ^ k →
      ∀ b : ℕ → ℤ,
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          typeIDisc a₀ k d (b d) ≤ (9 : ℝ) ^ k / (k : ℝ) ^ A := by
  obtain ⟨k₀, hk₀1, hdecay⟩ := sum_farey_coprime10_decay ha₀ (A + 1) (C_pref := 4) (by norm_num)
  refine ⟨k₀, hk₀1, fun k D hk hD1 hDk b => ?_⟩
  let g : ℕ → ℝ := fun q =>
    ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
      F10 a₀ k ((a : ℝ) / (q : ℝ))
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q =>
    Finset.sum_nonneg (fun a _ => F10_nonneg a₀ k _)
  have h1 :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
        typeIDisc a₀ k d (b d) ≤
      (9 : ℝ) ^ k *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hd_pos : 0 < d := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have hstep := typeIDisc_le_sum_F10 (k := k) ha₀ hd_pos (b d)
    rw [sum_Ioo_div_eq_sum_divisors_coprime hd_pos] at hstep
    simpa [g, div_eq_mul_inv, mul_assoc] using hstep
  have hswap :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
        (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q ≤
      (Real.log (D : ℝ) + 1) *
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q := by
    have hrew :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q =
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
          (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q := by
      simp_rw [Finset.mul_sum]
      trans ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
            if q ∣ d then (1 / (d : ℝ)) * g q else 0
      · refine Finset.sum_congr rfl (fun d hd => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hq1⟩
          refine ⟨⟨⟨hq1, le_trans (Nat.le_of_dvd (by omega) hdvd) hd.1.2⟩, ?_⟩, hdvd⟩
          exact hd.2.coprime_dvd_left hdvd
        · rintro ⟨⟨⟨hq1, _⟩, _⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hq1⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_mul]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq_pos : 0 < q := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hmult :
        ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
          (1 / (d : ℝ)) ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) := by
      have hsub :
          ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d) ⊆
          (Finset.Icc 1 D).image (fun m => q * m) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd.2 with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by nlinarith
        have hmD : m ≤ D := by nlinarith
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      calc ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))
          ≤ ∑ d ∈ (Finset.Icc 1 D).image (fun m => q * m), (1 / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ m ∈ Finset.Icc 1 D, (1 / ((q * m : ℕ) : ℝ)) := by
            rw [Finset.sum_image]
            intro m₁ _ m₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hq_pos heq
        _ = (∑ m ∈ Finset.Icc 1 D, (1 / (m : ℝ))) * (1 / (q : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            push_cast; ring
        _ ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (harmonic_sum_le_log_add_one hD1) (by positivity)
    calc (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q
        ≤ ((Real.log (D : ℝ) + 1) * (1 / (q : ℝ))) * g q :=
          mul_le_mul_of_nonneg_right hmult (hg_nonneg q)
      _ = (Real.log (D : ℝ) + 1) * ((1 / (q : ℝ)) * g q) := by ring
  have hlogD : Real.log (D : ℝ) + 1 ≤ 4 * (k : ℝ) := by
    have hD_le_10k : (D : ℝ) ≤ (10 : ℝ) ^ k := by
      have hnat : D ≤ 10 ^ k := le_trans (Nat.le_self_pow (n := 2) (by norm_num) D) (by omega)
      exact_mod_cast hnat
    have h1 : Real.log (D : ℝ) ≤ Real.log ((10 : ℝ) ^ k) :=
      Real.log_le_log (by exact_mod_cast hD1) hD_le_10k
    rw [Real.log_pow] at h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hk₀1 hk)
    nlinarith [log_ten_le_three]
  have hfarey := hdecay k D hk hDk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk₀1 hk))
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10), typeIDisc a₀ k d (b d)
      ≤ (9 : ℝ) ^ k * ((Real.log (D : ℝ) + 1) *
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hswap (by positivity))
    _ ≤ (9 : ℝ) ^ k * ((4 * (k : ℝ)) * (1 / (4 * (k : ℝ) ^ (A + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hlogD hfarey
          (Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (hg_nonneg q))
          (by positivity)
    _ = (9 : ℝ) ^ k / (k : ℝ) ^ A := by
        rw [pow_succ']
        field_simp [hkpos.ne']

end SuperPolynomialDecayAndTypeI

end Maynard2019PrimesMissingDecimalDigit
