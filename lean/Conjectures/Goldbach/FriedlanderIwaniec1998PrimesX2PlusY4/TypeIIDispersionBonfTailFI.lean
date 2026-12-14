import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocalFactorFI

/-!
# Friedlander–Iwaniec (1998) — Bonferroni Euler-Product Expansion and Truncation Tails

This module proves:
1. Exact Euler-product identities `fullDensS0_eq_sum_powerset` and `fullDensS2_eq_sum_powerset`.
2. Exponential Bonferroni truncation bounds `abs_bonfDensS0_sub_fullDensS0_le` and
   `abs_bonfDensS2_sub_fullDensS2_le`.
3. Pointwise bounds `abs_fullDensS0_le_one` and `abs_fullDensS2_le_divisors_sq`.
4. Exact local evaluations `localF0_of_dvd_gCross` and `localF2_le_P0_of_exact_dvd` at `p ≤ P₀`
   with `padicValNat p |gCross z₁ z₂| = 1` and `p ∤ z₁.re`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Exact Bonferroni Euler Expansion and Exponential Tail Bounds -/

lemma bonfSubsets_eq_filter_powerset (P₀ r : ℕ) :
    bonfSubsets P₀ r = (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r) := by
  ext S
  unfold bonfSubsets
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, by omega⟩
  · rintro ⟨hsub, hle⟩; exact ⟨S.card, by omega, hsub, rfl⟩

theorem fullDensS0_eq_sum_powerset (P₀ : ℕ) {z₁ z₂ : GaussianInt}
    (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0) :
    fullDensS0 P₀ z₁ z₂ =
      ∑ S ∈ (oddPrimesLe P₀).powerset, (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂ := by
  unfold fullDensS0 localF0
  have h1 : ∀ p ∈ oddPrimesLe P₀,
      localS0Factor P₀ ∅ z₁ z₂ p - localS0Factor P₀ {p} z₁ z₂ p =
      (-localS0Factor P₀ {p} z₁ z₂ p) + localS0Factor P₀ ∅ z₁ z₂ p := fun _ _ => by ring
  rw [Finset.prod_congr rfl h1,
      Finset.prod_add (fun p => -localS0Factor P₀ {p} z₁ z₂ p) (fun p => localS0Factor P₀ ∅ z₁ z₂ p)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_sub : S ⊆ oddPrimesLe P₀ := Finset.mem_powerset.mp hS
  rw [oddLocalDensityS0_eq_prod_oddPrimesLe hS_sub hz₁ hz₂, ← Finset.prod_sdiff hS_sub]
  have hprod_S : ∏ p ∈ S, (-localS0Factor P₀ {p} z₁ z₂ p) =
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, localS0Factor P₀ S z₁ z₂ p := by
    rw [Finset.prod_neg]
    congr 1
    exact Finset.prod_congr rfl fun p hp => localS0Factor_congr_mem (by simp [hp])
  have hprod_diff : ∏ p ∈ oddPrimesLe P₀ \ S, localS0Factor P₀ ∅ z₁ z₂ p =
      ∏ p ∈ oddPrimesLe P₀ \ S, localS0Factor P₀ S z₁ z₂ p :=
    Finset.prod_congr rfl fun p hp => localS0Factor_congr_mem (by simp [(Finset.mem_sdiff.mp hp).2])
  rw [hprod_S, hprod_diff]; ring

theorem fullDensS2_eq_sum_powerset (P₀ : ℕ) {z₁ z₂ : GaussianInt}
    (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0) (hcross : gCross z₁ z₂ ≠ 0) :
    fullDensS2 P₀ z₁ z₂ =
      ∑ S ∈ (oddPrimesLe P₀).powerset, (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂ := by
  unfold fullDensS2 localF2
  have h1 : ∀ p ∈ oddPrimesLe P₀,
      localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p =
      (-localS2Factor P₀ {p} z₁ z₂ p) + localS2Factor P₀ ∅ z₁ z₂ p := fun _ _ => by ring
  rw [Finset.prod_congr rfl h1,
      Finset.prod_add (fun p => -localS2Factor P₀ {p} z₁ z₂ p) (fun p => localS2Factor P₀ ∅ z₁ z₂ p),
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_sub : S ⊆ oddPrimesLe P₀ := Finset.mem_powerset.mp hS
  rw [oddLocalDensityS2_eq_prod_oddPrimesLe_mul_big hS_sub hz₁ hz₂ hcross, ← Finset.prod_sdiff hS_sub]
  have hprod_S : ∏ p ∈ S, (-localS2Factor P₀ {p} z₁ z₂ p) =
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, localS2Factor P₀ S z₁ z₂ p := by
    rw [Finset.prod_neg]
    congr 1
    exact Finset.prod_congr rfl fun p hp => localS2Factor_congr_mem (by simp [hp])
  have hprod_diff : ∏ p ∈ oddPrimesLe P₀ \ S, localS2Factor P₀ ∅ z₁ z₂ p =
      ∏ p ∈ oddPrimesLe P₀ \ S, localS2Factor P₀ S z₁ z₂ p :=
    Finset.prod_congr rfl fun p hp => localS2Factor_congr_mem (by simp [(Finset.mem_sdiff.mp hp).2])
  rw [hprod_S, hprod_diff]; ring

/-- Exponential tail bound for subset products of cardinality `> r`:
for `0 ≤ a p` and `1 ≤ t`,
`∑_{S ⊆ U, r < |S|} ∏_{p ∈ S} a(p) ≤ (t⁻¹)^r * exp(t * ∑_{p ∈ U} a(p))`. -/
lemma sum_powerset_gt_prod_le (U : Finset ℕ) (r : ℕ) (a : ℕ → ℝ) (t : ℝ)
    (ha : ∀ p ∈ U, 0 ≤ a p) (ht : 1 ≤ t) :
    ∑ S ∈ U.powerset.filter (fun S => r < S.card), (∏ p ∈ S, a p) ≤
      (t⁻¹) ^ r * Real.exp (t * ∑ p ∈ U, a p) := by
  have ht_pos : 0 < t := by linarith
  have hterm : ∀ S ∈ U.powerset.filter (fun S => r < S.card),
      ∏ p ∈ S, a p ≤ (t⁻¹) ^ r * ∏ p ∈ S, (t * a p) := by
    intro S hS
    have hS_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hcard := (Finset.mem_filter.mp hS).2
    have hnn : 0 ≤ ∏ p ∈ S, a p := Finset.prod_nonneg fun p hp => ha p (hS_sub hp)
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hpow : (1 : ℝ) ≤ (t⁻¹) ^ r * t ^ S.card := by
      have hge : t ^ r ≤ t ^ S.card := pow_le_pow_right₀ ht (by omega)
      calc (1 : ℝ) = (t⁻¹) ^ r * t ^ r := by rw [← mul_pow, inv_mul_cancel₀ ht_pos.ne', one_pow]
        _ ≤ (t⁻¹) ^ r * t ^ S.card := mul_le_mul_of_nonneg_left hge (by positivity)
    calc ∏ p ∈ S, a p = 1 * ∏ p ∈ S, a p := (one_mul _).symm
      _ ≤ ((t⁻¹) ^ r * t ^ S.card) * ∏ p ∈ S, a p := mul_le_mul_of_nonneg_right hpow hnn
      _ = (t⁻¹) ^ r * (t ^ S.card * ∏ p ∈ S, a p) := by ring
  have hsum_all : ∑ S ∈ U.powerset, (∏ p ∈ S, (t * a p)) = ∏ p ∈ U, (t * a p + 1) := by
    rw [Finset.prod_add (fun p => t * a p) (fun _ : ℕ => (1 : ℝ)) U]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  have hprod_exp : ∏ p ∈ U, (t * a p + 1) ≤ Real.exp (t * ∑ p ∈ U, a p) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => by have := ha p hp; positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (t * a p)]
  calc ∑ S ∈ U.powerset.filter (fun S => r < S.card), (∏ p ∈ S, a p)
      ≤ ∑ S ∈ U.powerset.filter (fun S => r < S.card), ((t⁻¹) ^ r * ∏ p ∈ S, (t * a p)) :=
        Finset.sum_le_sum hterm
    _ = (t⁻¹) ^ r * ∑ S ∈ U.powerset.filter (fun S => r < S.card), (∏ p ∈ S, (t * a p)) := by
        rw [Finset.mul_sum]
    _ ≤ (t⁻¹) ^ r * ∑ S ∈ U.powerset, (∏ p ∈ S, (t * a p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S hS _ => Finset.prod_nonneg fun p hp => mul_nonneg ht_pos.le (ha p (Finset.mem_powerset.mp hS hp)))
    _ = (t⁻¹) ^ r * ∏ p ∈ U, (t * a p + 1) := by rw [hsum_all]
    _ ≤ (t⁻¹) ^ r * Real.exp (t * ∑ p ∈ U, a p) :=
        mul_le_mul_of_nonneg_left hprod_exp (by positivity)

/-- Elementary telescoping bound: `∑_{p ∈ oddPrimesLe P₀} 1 / p^2 ≤ 1`. -/
lemma sum_inv_sq_oddPrimesLe_le (P₀ : ℕ) :
    ∑ p ∈ oddPrimesLe P₀, (1 / ((p : ℝ) ^ 2)) ≤ 1 := by
  have hsub : oddPrimesLe P₀ ⊆ Finset.Icc 2 (max 2 P₀) := by
    intro p hp
    have hi := mem_oddPrimesLe_iff.mp hp
    have h2 := hi.1.two_le
    exact Finset.mem_Icc.mpr ⟨h2, le_trans hi.2.2 (le_max_right 2 P₀)⟩
  have h1 : ∀ n ∈ Finset.Icc 2 (max 2 P₀),
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have htele : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 1
      · subst hm; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hm2]
        simp only [Nat.add_sub_cancel]
        ring
  calc ∑ p ∈ oddPrimesLe P₀, (1 / ((p : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.Icc 2 (max 2 P₀), (1 / ((n : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 2 (max 2 P₀), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum h1
    _ = 1 - 1 / ((max 2 P₀ : ℕ) : ℝ) := htele (max 2 P₀) (le_max_left 2 P₀)
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((max 2 P₀ : ℕ) : ℝ) := by positivity
        linarith

/-- Bonferroni truncation error for `S₀`: `|bonfDensS0 - fullDensS0| ≤ (1/4)^r * exp(4)`. -/
theorem abs_bonfDensS0_sub_fullDensS0_le (P₀ r : ℕ) {z₁ z₂ : GaussianInt}
    (hz₁ : z₁.norm ≠ 0) (hz₂ : z₂.norm ≠ 0) :
    |bonfDensS0 P₀ r z₁ z₂ - fullDensS0 P₀ z₁ z₂| ≤ (1 / 4 : ℝ) ^ r * Real.exp 4 := by
  rw [fullDensS0_eq_sum_powerset P₀ hz₁ hz₂]
  unfold bonfDensS0
  rw [bonfSubsets_eq_filter_powerset]
  have hdiff : ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r),
        (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂ -
      ∑ S ∈ (oddPrimesLe P₀).powerset,
        (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂ =
      -∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
        (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂ := by
    have hsplit : (oddPrimesLe P₀).powerset =
        (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r) ∪
        (oddPrimesLe P₀).powerset.filter (fun S => r < S.card) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro h; by_cases hle : S.card ≤ r
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint ((oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r))
        ((oddPrimesLe P₀).powerset.filter (fun S => r < S.card)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hsum_all : ∑ S ∈ (oddPrimesLe P₀).powerset, (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂ =
        (∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r), (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂) +
        (∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card), (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    linarith
  rw [hdiff, abs_neg]
  calc |∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          (-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂|
      ≤ ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          |(-1 : ℝ) ^ S.card * oddLocalDensityS0 P₀ S z₁ z₂| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          oddLocalDensityS0 P₀ S z₁ z₂ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (oddLocalDensityS0_nonneg P₀ S z₁ z₂)]
    _ ≤ ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          (∏ p ∈ S, (1 / ((p : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun S hS =>
          oddLocalDensityS0_le (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hz₁ hz₂
    _ ≤ ((4 : ℝ)⁻¹) ^ r * Real.exp (4 * ∑ p ∈ oddPrimesLe P₀, (1 / ((p : ℝ) ^ 2))) :=
        sum_powerset_gt_prod_le (oddPrimesLe P₀) r (fun p => 1 / ((p : ℝ) ^ 2)) 4
          (fun _ _ => by positivity) (by norm_num)
    _ ≤ (1 / 4 : ℝ) ^ r * Real.exp 4 := by
        rw [one_div]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [sum_inv_sq_oddPrimesLe_le P₀]

/-- Harmonic sum bound `∑_{n=1}^N 1/n ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          have hneg : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
            rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_div hm1_pos.ne' hm_pos.ne']; ring
          linarith
        have heq : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

/-- Number of distinct prime factors of `n ≥ 1` is at most `2 * log n` (since `2^ω(n) ≤ n`). -/
lemma primeFactors_card_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h2R : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast h2pow
  have hlog : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card) h2R
    rwa [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  nlinarith

/-- Bonferroni truncation error for `S₂`: for any cutoff `N ≥ 1`,
`|bonfDensS2 - fullDensS2| ≤ τ(|gCross|)^2 * (1/4)^r * exp(4 * (2 + log N + 2 * log |gCross| / N))`. -/
theorem abs_bonfDensS2_sub_fullDensS2_le (P₀ r N : ℕ) (hN : 1 ≤ N)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hz1_ne : z₁.norm ≠ 0) (hz2_ne : z₂.norm ≠ 0) (hcross : gCross z₁ z₂ ≠ 0) :
    |bonfDensS2 P₀ r z₁ z₂ - fullDensS2 P₀ z₁ z₂| ≤
      (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) * (1 / 4 : ℝ) ^ r *
        Real.exp (4 * (2 + Real.log (N : ℝ) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ))) := by
  rw [fullDensS2_eq_sum_powerset P₀ hz1_ne hz2_ne hcross]
  unfold bonfDensS2
  rw [bonfSubsets_eq_filter_powerset]
  have hdiff : ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r),
        (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂ -
      ∑ S ∈ (oddPrimesLe P₀).powerset,
        (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂ =
      -∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
        (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂ := by
    have hsplit : (oddPrimesLe P₀).powerset =
        (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r) ∪
        (oddPrimesLe P₀).powerset.filter (fun S => r < S.card) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro h; by_cases hle : S.card ≤ r
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint ((oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r))
        ((oddPrimesLe P₀).powerset.filter (fun S => r < S.card)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hsum_all : ∑ S ∈ (oddPrimesLe P₀).powerset, (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂ =
        (∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => S.card ≤ r), (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂) +
        (∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card), (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj
    linarith
  rw [hdiff, abs_neg]
  set a : ℕ → ℝ := fun p => if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 1 / ((p : ℝ) ^ 2)
  have hsum_a : ∑ p ∈ oddPrimesLe P₀, a p ≤
      2 + Real.log (N : ℝ) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ) := by
    have h1 : ∀ p ∈ oddPrimesLe P₀, a p ≤
        1 / ((p : ℝ) ^ 2) + (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 0) := by
      intro p _; dsimp only [a]
      split_ifs
      · linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
      · linarith
    have h2 : ∑ p ∈ oddPrimesLe P₀, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 0) ≤
        (1 + Real.log (N : ℝ)) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ) := by
      rw [← Finset.sum_filter]
      set F : Finset ℕ := (oddPrimesLe P₀).filter (fun p : ℕ => (p : ℤ) ∣ gCross z₁ z₂)
      have hsplitF : F = F.filter (fun p => p ≤ N) ∪ F.filter (fun p => N < p) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro h; by_cases hle : p ≤ N
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisjF : Disjoint (F.filter (fun p => p ≤ N)) (F.filter (fun p => N < p)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
      change ∑ p ∈ F, (1 / (p : ℝ)) ≤ _
      rw [hsplitF, Finset.sum_union hdisjF]
      have hlo : ∑ p ∈ F.filter (fun p => p ≤ N), (1 / (p : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
        have hsub : F.filter (fun p => p ≤ N) ⊆ Finset.Icc 1 N := by
          intro p hp
          have hmem := (Finset.mem_filter.mp hp).1
          have hle := (Finset.mem_filter.mp hp).2
          have hp1 := (mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp hmem).1).1.one_le
          exact Finset.mem_Icc.mpr ⟨hp1, hle⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (sum_inv_Icc_le_one_add_log hN)
      have hhi : ∑ p ∈ F.filter (fun p => N < p), (1 / (p : ℝ)) ≤
          2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ) := by
        have hsub_pf : F.filter (fun p => N < p) ⊆ (gCross z₁ z₂).natAbs.primeFactors := by
          intro p hp
          have hmem := (Finset.mem_filter.mp hp).1
          have hpr := (mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp hmem).1).1
          have hdvd := Int.natCast_dvd.mp (Finset.mem_filter.mp hmem).2
          exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hcross⟩
        have hterm : ∀ p ∈ F.filter (fun p => N < p), (1 / (p : ℝ)) ≤ 1 / (N : ℝ) := by
          intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlt.le)
        have hcross_pos : 1 ≤ (gCross z₁ z₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcross)
        calc ∑ p ∈ F.filter (fun p => N < p), (1 / (p : ℝ))
            ≤ ∑ _p ∈ F.filter (fun p => N < p), (1 / (N : ℝ)) := Finset.sum_le_sum hterm
          _ = ((F.filter (fun p => N < p)).card : ℝ) * (1 / (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((gCross z₁ z₂).natAbs.primeFactors.card : ℝ) * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_pf) (by positivity)
          _ ≤ (2 * Real.log ((gCross z₁ z₂).natAbs : ℝ)) * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (primeFactors_card_le_two_mul_log hcross_pos) (by positivity)
          _ = 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ) := by ring
      linarith
    calc ∑ p ∈ oddPrimesLe P₀, a p
        ≤ ∑ p ∈ oddPrimesLe P₀, (1 / ((p : ℝ) ^ 2) + (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 0)) :=
          Finset.sum_le_sum h1
      _ = (∑ p ∈ oddPrimesLe P₀, (1 / ((p : ℝ) ^ 2))) +
          (∑ p ∈ oddPrimesLe P₀, (if (p : ℤ) ∣ gCross z₁ z₂ then 1 / (p : ℝ) else 0)) :=
          Finset.sum_add_distrib
      _ ≤ 1 + ((1 + Real.log (N : ℝ)) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ)) :=
          (add_le_add) (sum_inv_sq_oddPrimesLe_le P₀) h2
      _ = 2 + Real.log (N : ℝ) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ) := by ring
  calc |∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          (-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂|
      ≤ ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          |(-1 : ℝ) ^ S.card * oddLocalDensityS2 P₀ S z₁ z₂| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          oddLocalDensityS2 P₀ S z₁ z₂ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (oddLocalDensityS2_nonneg P₀ S z₁ z₂)]
    _ ≤ ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card),
          ((((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) * ∏ p ∈ S, a p) :=
        Finset.sum_le_sum fun S hS =>
          oddLocalDensityS2_le (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hz₁ hz₂ hz1_ne hz2_ne hcross
    _ = (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) *
          ∑ S ∈ (oddPrimesLe P₀).powerset.filter (fun S => r < S.card), (∏ p ∈ S, a p) := by
        rw [Finset.mul_sum]
    _ ≤ (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) *
          (((4 : ℝ)⁻¹) ^ r * Real.exp (4 * ∑ p ∈ oddPrimesLe P₀, a p)) :=
        mul_le_mul_of_nonneg_left
          (sum_powerset_gt_prod_le (oddPrimesLe P₀) r a 4 (fun _ _ => by dsimp only [a]; split_ifs <;> positivity) (by norm_num))
          (by positivity)
    _ ≤ (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) *
          ((1 / 4 : ℝ) ^ r * Real.exp (4 * (2 + Real.log (N : ℝ) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ)))) := by
        rw [one_div]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
        linarith
    _ = (((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2) * (1 / 4 : ℝ) ^ r *
          Real.exp (4 * (2 + Real.log (N : ℝ) + 2 * Real.log ((gCross z₁ z₂).natAbs : ℝ) / (N : ℝ))) := by ring

/-- Pointwise upper bound on `|fullDensS0|`: `|fullDensS0 P₀ z₁ z₂| ≤ 1`. -/
lemma abs_fullDensS0_le_one (P₀ : ℕ) (z₁ z₂ : GaussianInt) :
    |fullDensS0 P₀ z₁ z₂| ≤ 1 := by
  unfold fullDensS0 localF0
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  have h0 : 0 ≤ localS0Factor P₀ ∅ z₁ z₂ p := localS0Factor_nonneg P₀ ∅ z₁ z₂ p
  have h1 : localS0Factor P₀ ∅ z₁ z₂ p ≤ 1 := localS0Factor_not_mem_le_one P₀ z₁ z₂ (Finset.notMem_empty p)
  have h2 : 0 ≤ localS0Factor P₀ {p} z₁ z₂ p := localS0Factor_nonneg P₀ {p} z₁ z₂ p
  have h3 : localS0Factor P₀ {p} z₁ z₂ p ≤ 1 := by
    have hp3 : 3 ≤ p := by
      have hi := mem_oddPrimesLe_iff.mp hp
      have h2' := hi.1.two_le; rcases hi.2.1 with ⟨m, hm⟩; omega
    have hle := localS0Factor_mem_le P₀ z₁ z₂ (Finset.mem_singleton_self p)
    have hsq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      nlinarith
    exact hle.trans ((div_le_one (by positivity)).mpr hsq)
  rw [abs_le]; constructor <;> linarith

/-- Pointwise upper bound on `|fullDensS2|`: for primitive `z₁, z₂` and `gCross z₁ z₂ ≠ 0`,
`|fullDensS2 P₀ z₁ z₂| ≤ τ(|gCross|)^2`. -/
theorem abs_fullDensS2_le_divisors_sq (P₀ : ℕ) {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) (hcross : gCross z₁ z₂ ≠ 0) :
    |fullDensS2 P₀ z₁ z₂| ≤ ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2 := by
  have hcross_ne : (gCross z₁ z₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  set D := (gCross z₁ z₂).natAbs.primeFactors
  unfold fullDensS2 localF2
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  have hle_small : ∏ p ∈ oddPrimesLe P₀, |localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p| ≤
      ∏ p ∈ oddPrimesLe P₀ ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := by
    have hterm : ∀ p ∈ oddPrimesLe P₀,
        |localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p| ≤
        if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) else 1 := by
      intro p hp
      have hi := mem_oddPrimesLe_iff.mp hp
      have h0 : 0 ≤ localS2Factor P₀ ∅ z₁ z₂ p := localS2Factor_nonneg P₀ ∅ z₁ z₂ p
      have h1 : 0 ≤ localS2Factor P₀ {p} z₁ z₂ p := localS2Factor_nonneg P₀ {p} z₁ z₂ p
      by_cases hpD : p ∈ D
      · rw [if_pos hpD]
        have ha := localS2Factor_not_mem_le P₀ hi.1 hi.2.1 (Finset.notMem_empty p) hz₁ hz₂
        have hb := localS2Factor_mem_le P₀ hi.1 hi.2.1 (Finset.mem_singleton_self p) hi.2.2 hz₁ hz₂
        have hdvd : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpD)
        rw [if_pos hdvd] at hb
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi.1.one_le
        have hb' : localS2Factor P₀ {p} z₁ z₂ p ≤ ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) :=
          hb.trans (div_le_self (by positivity) hp1)
        have ha' : localS2Factor P₀ ∅ z₁ z₂ p ≤ ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := by
          have : ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) ≤
              ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : padicValNat p (gCross z₁ z₂).natAbs + 1 ≤ padicValNat p (gCross z₁ z₂).natAbs + 2)
          linarith
        rw [abs_le]; constructor <;> linarith
      · rw [if_neg hpD]
        have hnd : ¬ (p : ℤ) ∣ gCross z₁ z₂ := fun hd =>
          hpD (Nat.mem_primeFactors.mpr ⟨hi.1, Int.natCast_dvd.mp hd, hcross_ne⟩)
        rw [localS2Factor_eq_localS0Factor_of_not_dvd ∅ hi.1 (fun h => (Finset.notMem_empty p h).elim) hnd,
            localS2Factor_eq_localS0Factor_of_not_dvd {p} hi.1 (fun _ => hi.2.2) hnd]
        have ha := localS0Factor_not_mem_le_one P₀ z₁ z₂ (Finset.notMem_empty p)
        have hb := localS0Factor_mem_le P₀ z₁ z₂ (Finset.mem_singleton_self p)
        have hsq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi.1.one_le
          nlinarith
        have hb' : localS0Factor P₀ {p} z₁ z₂ p ≤ 1 := hb.trans ((div_le_one (by positivity)).mpr hsq)
        have ha0 := localS0Factor_nonneg P₀ ∅ z₁ z₂ p
        have hb0 := localS0Factor_nonneg P₀ {p} z₁ z₂ p
        rw [abs_le]; constructor <;> linarith
    calc ∏ p ∈ oddPrimesLe P₀, |localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p|
        ≤ ∏ p ∈ oddPrimesLe P₀, (if p ∈ D then ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) else 1) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hterm
      _ = ∏ p ∈ oddPrimesLe P₀ ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          rfl
  have hle_big : ∏ p ∈ bigOddPrimes P₀ z₁ z₂, |localS2Factor P₀ ∅ z₁ z₂ p| ≤
      ∏ p ∈ bigOddPrimes P₀ z₁ z₂, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hi := mem_bigOddPrimes_iff.mp hp
    rw [abs_of_nonneg (localS2Factor_nonneg P₀ ∅ z₁ z₂ p)]
    exact (localS2Factor_not_mem_le P₀ hi.1 hi.2.1 (Finset.notMem_empty p) hz₁ hz₂).trans (by
      exact_mod_cast (by omega : padicValNat p (gCross z₁ z₂).natAbs + 1 ≤ padicValNat p (gCross z₁ z₂).natAbs + 2))
  have hdisj : Disjoint (oddPrimesLe P₀ ∩ D) (bigOddPrimes P₀ z₁ z₂) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle := (mem_oddPrimesLe_iff.mp (Finset.mem_inter.mp h1).1).2.2
    have hgt := (mem_bigOddPrimes_iff.mp h2).2.2.1
    omega
  have hsubD : (oddPrimesLe P₀ ∩ D) ∪ bigOddPrimes P₀ z₁ z₂ ⊆ D := by
    refine Finset.union_subset Finset.inter_subset_right ?_
    intro p hp
    have hi := mem_bigOddPrimes_iff.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hi.1, hi.2.2.2.1, hi.2.2.2.2⟩
  calc (∏ p ∈ oddPrimesLe P₀, |localS2Factor P₀ ∅ z₁ z₂ p - localS2Factor P₀ {p} z₁ z₂ p|) *
        (∏ p ∈ bigOddPrimes P₀ z₁ z₂, |localS2Factor P₀ ∅ z₁ z₂ p|)
      ≤ (∏ p ∈ oddPrimesLe P₀ ∩ D, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) *
        (∏ p ∈ bigOddPrimes P₀ z₁ z₂, ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ)) :=
        mul_le_mul hle_small hle_big (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ p ∈ (oddPrimesLe P₀ ∩ D) ∪ bigOddPrimes P₀ z₁ z₂,
          ((padicValNat p (gCross z₁ z₂).natAbs + 2 : ℕ) : ℝ) := (Finset.prod_union hdisj).symm
    _ ≤ ((gCross z₁ z₂).natAbs.divisors.card : ℝ) ^ 2 :=
        prod_padicValNat_add_two_le_divisors_sq hcross_ne _ hsubD

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
