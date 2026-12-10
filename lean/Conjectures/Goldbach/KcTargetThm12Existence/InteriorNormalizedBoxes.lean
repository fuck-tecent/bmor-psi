import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts

-- From InteriorTypeIIBlocks.
section

/- The dyadic decomposition, Vaughan coefficient bounds, and coprimality
   reindexing are adapted from zicanc, KcTargetThm12Asymptotic/TypeII.lean,
   verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset Filter

/-- The dyadic blocks `(D * 2 ^ i, 2 * (D * 2 ^ i)]`, `i < n`, tile `(D, D * 2 ^ n]`. -/
theorem typeII_dyadic (g : ℕ → ℂ) (D n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x =
      ∑ x ∈ Finset.Ioc D (D * 2 ^ n), g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : D * 2 ^ (n + 1) = 2 * (D * 2 ^ n) := by ring
    rw [Finset.sum_range_succ, ih, h]
    exact Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right D (Nat.two_pow_pos n))
      (Nat.le_mul_of_pos_left _ (by norm_num))

/-- A sum over `[D + 1, N]` of a function vanishing beyond `N`, cut into dyadic blocks. -/
theorem typeII_sum_dyadic (g : ℕ → ℂ) (D N n : ℕ) (hN : N ≤ D * 2 ^ n)
    (hg : ∀ x, N < x → g x = 0) :
    ∑ x ∈ Finset.Icc (D + 1) N, g x =
      ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x := by
  rw [typeII_dyadic, Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) (fun x hx hx' => hg x ?_)
  rw [Finset.mem_Ioc] at hx hx'
  exact lt_of_not_ge (fun h => hx' ⟨hx.1, h⟩)

/-- The two-dimensional dyadic decomposition. -/
theorem typeII_sum_dyadic2 (f : ℕ → ℕ → ℂ) (D R N n : ℕ)
    (hND : N ≤ D * 2 ^ n) (hNR : N ≤ R * 2 ^ n)
    (hf : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0) :
    ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r := by
  have h1 : ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        ∑ r ∈ Finset.Icc (R + 1) N, f d r := by
    refine typeII_sum_dyadic (fun d => ∑ r ∈ Finset.Icc (R + 1) N, f d r) D N n hND
      (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 R) (Finset.mem_Icc.mp hr).1
    exact hf d r (by omega) hr1 (Or.inl hd)
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := by
    have := (Finset.mem_Ioc.mp hd).1
    omega
  exact typeII_sum_dyadic (fun r => f d r) R N n hNR
    (fun r hr => hf d r hd1 (by omega) (Or.inr hr))

/-- The facts about large `N` that are used below. -/
theorem typeII_eventually : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((D0 N : ℕ) : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((R0 N : ℕ) : ℝ) ∧ 3 ≤ Real.log (N : ℝ) := by
  refine ⟨2 ^ 100, fun N hN => ?_⟩
  have hN' : ((2 : ℝ) ^ (100 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN'
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h : ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := h.symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
  have h3 : (N : ℝ) ^ ((3 : ℝ) / 50) =
      (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_add hN0]
    congr 1
    norm_num
  have h4 : (N : ℝ) ^ ((2 : ℝ) / 5) =
      (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [← Real.rpow_add hN0]
    congr 1
    norm_num
  have h5 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((7 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h6 : (N : ℝ) ^ ((3 : ℝ) / 50) < ((D0 N : ℕ) : ℝ) + 1 := by
    unfold D0 U0
    exact Nat.lt_floor_add_one _
  have h7 : (N : ℝ) ^ ((2 : ℝ) / 5) < ((R0 N : ℕ) : ℝ) + 1 := by
    unfold R0 V0
    exact Nat.lt_floor_add_one _
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := le_trans zero_le_one h1
  refine ⟨le_trans (by norm_num) hN, ?_, ?_, ?_⟩
  · rw [h3] at h6
    linarith [mul_le_mul_of_nonneg_left h2 h0]
  · rw [h4] at h7
    linarith [mul_le_mul_of_nonneg_left (le_trans h2 h5) h0]
  · have h8 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN'
    rw [Real.log_pow] at h8
    have h9 := Real.log_two_gt_d9
    push_cast at h8
    linarith

/-- The number of dyadic boxes. -/
theorem typeII_count (N : ℕ) (hN : 2 ≤ N) (hL : 3 ≤ Real.log (N : ℝ)) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  push_cast
  linarith

/-- The truncated divisor sum of the von Mangoldt function is at most the logarithm. -/
theorem typeII_norm_cV_le (V₀ : ℝ) (n : ℕ) : ‖cV V₀ n‖ ≤ Real.log (n : ℝ) := by
  have h1 : ∀ ℓ : ℕ, ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ =
      ArithmeticFunction.vonMangoldt ℓ := fun ℓ => by
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  unfold cV
  refine (norm_sum_le _ _).trans ?_
  simp only [h1]
  rw [← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ℓ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem typeII_norm_Rz_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz
  split_ifs <;> simp

/-- All prime factors exceed `z` exactly when the least one does. -/
theorem typeII_nu_eq (z : ℝ) (m : ℕ) :
    nu z m = (if m = 1 ∨ z < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  unfold nu Rz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases h1 : m = 1
  · subst h1
    simp
  have hiff : (∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔ z < (m.minFac : ℝ) := by
    constructor
    · intro h
      exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, hm.ne'⟩)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      have hle' : ((m.minFac : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      exact lt_of_lt_of_le h hle'
  by_cases h : z < (m.minFac : ℝ)
  · have hall : ∀ p ∈ m.primeFactors, z < (p : ℝ) := hiff.mpr h
    have hor : m = 1 ∨ z < (m.minFac : ℝ) := Or.inr h
    rw [ite_eq_left hall, ite_eq_left hor, mul_one]
  · have hall : ¬ ∀ p ∈ m.primeFactors, z < (p : ℝ) := fun h' => h (hiff.mp h')
    have hor : ¬ (m = 1 ∨ z < (m.minFac : ℝ)) := by
      rintro (h' | h')
      · exact h1 h'
      · exact h h'
    rw [ite_eq_right hall, ite_eq_right hor, mul_zero]

/-- The average over the multipliers vanishes at `N - v` when `v` is not prime to `N`. -/
theorem typeII_Gf_eq_zero {ζ ε : ℝ} {N k : ℕ} (hA : AGood ζ ε N k) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : ¬ Nat.Coprime v N) :
    Gf ε N k c (N - v) = 0 := by
  rw [Gf_eq, Finset.sum_eq_zero, mul_zero]
  intro a ha
  obtain ⟨haA, hdvd⟩ := Finset.mem_filter.mp ha
  apply hc0
  intro hcop
  apply hv
  have hg1 : Nat.gcd v N ∣ a * ((N - v) / a) := by
    rw [Nat.mul_div_cancel' hdvd]
    exact Nat.dvd_sub (Nat.gcd_dvd_right v N) (Nat.gcd_dvd_left v N)
  have hg2 : Nat.Coprime (Nat.gcd v N) a :=
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right v N) (hA.cop a haA)).symm
  have hg3 : Nat.gcd v N ∣ (N - v) / a := hg2.dvd_of_dvd_mul_left hg1
  have hg4 : Nat.gcd v N ∣ Nat.gcd ((N - v) / a) N := Nat.dvd_gcd hg3 (Nat.gcd_dvd_right v N)
  have hg5 : Nat.gcd ((N - v) / a) N = 1 := hcop
  rw [hg5] at hg4
  exact Nat.eq_one_of_dvd_one hg4

/-- The function `Fc` vanishes at the integers that are not prime to `N`. -/
theorem typeII_Fc_eq_zero {ζ ε : ℝ} {N k : ℕ} (hA : AGood ζ ε N k) (η : ℝ) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (v : ℕ) (hv : ¬ Nat.Coprime v N) :
    Fc ε η N k c v = 0 := by
  unfold Fc
  by_cases h : u0 η N ≤ v ∧ v ≤ v0 η N
  · rw [ite_eq_left h]
    exact typeII_Gf_eq_zero hA c hc0 v hv
  · rw [ite_eq_right h]

/-- A dyadic box of the Type II sum, in the shape of the bilinear estimate. -/
theorem typeII_block {ζ ε : ℝ} {N k : ℕ} (η : ℝ) (hA : AGood ζ ε N k) (c : ℕ → ℂ)
    (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) (M₂ a b : ℕ) (β : ℕ → ℂ)
    (hβ : ∀ n, β n = if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N then
      cV (V0 N) n * Rz (zz ζ N) n else 0) :
    ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nu (zz ζ N) d * cV (V0 N) r * Rz (zz ζ N) r * Fc ε η N k c (d * r) =
      ∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ zz ζ N < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter
            (fun n => Nat.Coprime n N ∧ u0 η N ≤ m * n ∧ m * n ≤ v0 η N),
          β n * Gf ε N k c (N - m * n) := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← typeII_nu_eq]
  by_cases hm : Nat.Coprime m N
  · rw [ite_eq_left hm, mul_one, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
    by_cases hcond : Nat.Coprime r N ∧ u0 η N ≤ m * r ∧ m * r ≤ v0 η N
    · have hβr : M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N := ⟨hr1, hr2, hcond.1⟩
      have hF : Fc ε η N k c (m * r) = Gf ε N k c (N - m * r) := by
        unfold Fc
        rw [ite_eq_left hcond.2]
      rw [ite_eq_left hcond, hβ r, ite_eq_left hβr, hF]
      ring
    · have hF : Fc ε η N k c (m * r) = 0 := by
        by_cases hr3 : Nat.Coprime r N
        · have hno : ¬ (u0 η N ≤ m * r ∧ m * r ≤ v0 η N) := fun h => hcond ⟨hr3, h⟩
          unfold Fc
          rw [ite_eq_right hno]
        · exact typeII_Fc_eq_zero hA η c hc0 (m * r)
            (fun h => hr3 (Nat.Coprime.coprime_mul_left h))
      rw [ite_eq_right hcond, hF, mul_zero, mul_zero]
  · rw [ite_eq_right hm, mul_zero, zero_mul]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have hF : Fc ε η N k c (m * r) = 0 :=
      typeII_Fc_eq_zero hA η c hc0 (m * r) (fun h => hm (Nat.Coprime.coprime_mul_right h))
    rw [hF, mul_zero]

end KcSieveInterior

end

-- From InteriorActiveBoxes.
section

namespace KcSieveInterior

open Finset

/-- A dyadic box `(M₁, 2M₁] × (M₂, 2M₂]` that meets the middle product range
must satisfy these two inequalities. -/
def BoxCanMeet (N M₁ M₂ : ℕ) : Prop :=
  N ≤ 16 * (M₁ * M₂) ∧ M₁ * M₂ ≤ N

instance (N M₁ M₂ : ℕ) : Decidable (BoxCanMeet N M₁ M₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem boxCanMeet_of_product {N M₁ M₂ d r : ℕ}
    (hd : d ∈ Finset.Ioc M₁ (2 * M₁)) (hr : r ∈ Finset.Ioc M₂ (2 * M₂))
    (hlo : u0 (1 / 4) N ≤ d * r) (hhi : d * r ≤ v0 (1 / 4) N) :
    BoxCanMeet N M₁ M₂ := by
  obtain ⟨hdlo, hdhi⟩ := Finset.mem_Ioc.mp hd
  obtain ⟨hrlo, hrhi⟩ := Finset.mem_Ioc.mp hr
  have h1 : (N : ℝ) / 4 ≤ ((d * r : ℕ) : ℝ) := by
    calc
      (N : ℝ) / 4 = (1 / 4 : ℝ) * (N : ℝ) := by ring
      _ ≤ (u0 (1 / 4) N : ℝ) := Nat.le_ceil _
      _ ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hlo
  have h2 : N ≤ 4 * (d * r) := by exact_mod_cast (show (N : ℝ) ≤ 4 * ↑(d * r : ℕ) by linarith)
  have h3 : v0 (1 / 4) N ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  constructor
  · calc
      N ≤ 4 * (d * r) := h2
      _ ≤ 4 * ((2 * M₁) * (2 * M₂)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdhi hrhi)
      _ = 16 * (M₁ * M₂) := by ring
  · exact (Nat.mul_le_mul hdlo.le hrlo.le).trans (hhi.trans h3)

/-- For a fixed first dyadic scale only five second scales can meet the middle range. -/
theorem active_box_card {N M R n : ℕ} (hM : 0 < M) (hR : 0 < R) :
    ((Finset.range n).filter (fun j => BoxCanMeet N M (R * 2 ^ j))).card ≤ 5 := by
  let A := (Finset.range n).filter (fun j => BoxCanMeet N M (R * 2 ^ j))
  change A.card ≤ 5
  by_cases hA : A.Nonempty
  · let j₀ := A.min' hA
    have hj₀ : j₀ ∈ A := Finset.min'_mem _ _
    have hbase := (Finset.mem_filter.mp hj₀).2.1
    have hpositive : 0 < M * (R * 2 ^ j₀) := Nat.mul_pos hM (Nat.mul_pos hR (Nat.two_pow_pos _))
    have hsub : A ⊆ Finset.Icc j₀ (j₀ + 4) := by
      intro j hj
      apply Finset.mem_Icc.mpr
      refine ⟨Finset.min'_le _ _ hj, ?_⟩
      by_contra! hlarge
      have hpow : (2 : ℕ) ^ (j₀ + 5) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmult : 32 * (M * (R * 2 ^ j₀)) ≤ M * (R * 2 ^ j) := by
        calc
          32 * (M * (R * 2 ^ j₀)) = M * (R * 2 ^ (j₀ + 5)) := by rw [pow_add]; norm_num; ring
          _ ≤ M * (R * 2 ^ j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      have htop := (Finset.mem_filter.mp hj).2.2
      omega
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

end KcSieveInterior

end

-- From InteriorNormalizedBoxes.
section

namespace KcSieveInterior

open Finset

/-- The exact second Vaughan coefficient after division by `log N`. -/
noncomputable def vaughanBeta (ζ : ℝ) (N R r : ℕ) : ℂ :=
  if R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N then
    (cV (V0 N) r * Rz (zz ζ N) r) / (Real.log (N : ℝ) : ℂ)
  else 0

theorem vaughanBeta_norm_le_one {ζ : ℝ} {N : ℕ} (hN : 2 ≤ N) (R r : ℕ) :
    ‖vaughanBeta ζ N R r‖ ≤ 1 := by
  unfold vaughanBeta
  split_ifs with h
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast show 1 ≤ r by omega
    have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2.2
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_one hL]
    calc
      ‖cV (V0 N) r‖ * ‖Rz (zz ζ N) r‖ ≤ Real.log (r : ℝ) * 1 :=
        mul_le_mul (typeII_norm_cV_le _ _) (typeII_norm_Rz_le _ _) (norm_nonneg _) (Real.log_nonneg hr1)
      _ ≤ Real.log (N : ℝ) := by simpa using Real.log_le_log (by positivity) hrN
  · simp

theorem vaughanBeta_support {ζ : ℝ} {N R r : ℕ} (h : vaughanBeta ζ N R r ≠ 0) :
    R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ (r = 1 ∨ zz ζ N < (r.minFac : ℝ)) := by
  unfold vaughanBeta at h
  split_ifs at h with hR
  · refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
    by_contra! hbad
    have hp : r.minFac ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hbad.1, Nat.minFac_dvd r, by omega⟩
    have hzero : Rz (zz ζ N) r = 0 := by
      unfold Rz
      refine ite_eq_right ?_
      exact fun hall => (not_lt.mpr hbad.2) (hall _ hp)
    simp [hzero] at h
  · exact False.elim (h rfl)

/-- The input shape of the interior bilinear bound, with both coefficients rough
and the product constrained to the middle half. -/
noncomputable def interiorBilinearBox (ζ ε : ℝ) (N k M R : ℕ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc M (2 * M),
    (if m = 1 ∨ zz ζ N < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if Nat.Coprime m N then (1 : ℂ) else 0) *
    ∑ r ∈ (Finset.Ioc R (2 * R)).filter
        (fun r => Nat.Coprime r N ∧ u0 (1 / 4) N ≤ m * r ∧ m * r ≤ v0 (1 / 4) N),
      β r * Gf ε N k c (N - m * r)

theorem typeII_normalized_box_eq {ζ ε : ℝ} {N k M R : ℕ} (hN : 2 ≤ N)
    (hA : AGood ζ ε N k) (c : ℕ → ℂ) (hc0 : ∀ n, ¬ Nat.Coprime n N → c n = 0) :
    (∑ d ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      nu (zz ζ N) d * cV (V0 N) r * Rz (zz ζ N) r * Fc ε (1 / 4) N k c (d * r)) =
    (Real.log (N : ℝ) : ℂ) * interiorBilinearBox ζ ε N k M R c (vaughanBeta ζ N R) := by
  let β₀ : ℕ → ℂ := fun r =>
    if R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N then cV (V0 N) r * Rz (zz ζ N) r else 0
  rw [typeII_block (1 / 4) hA c hc0 R M (2 * M) β₀ (fun _ => rfl)]
  unfold interiorBilinearBox
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  let S := (Finset.Ioc R (2 * R)).filter
    (fun r => Nat.Coprime r N ∧ u0 (1 / 4) N ≤ m * r ∧ m * r ≤ v0 (1 / 4) N)
  have hinner : (∑ r ∈ S, β₀ r * Gf ε N k c (N - m * r)) =
      (Real.log (N : ℝ) : ℂ) * ∑ r ∈ S, vaughanBeta ζ N R r * Gf ε N k c (N - m * r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp (show r ∈ (Finset.Ioc R (2 * R)).filter _ from hr)
    obtain ⟨hRr, hrR⟩ := Finset.mem_Ioc.mp hr1
    have hvN : v0 (1 / 4) N ≤ N := by
      apply Nat.floor_le_of_le
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1.pos
    have hrN : r ≤ N :=
      (Nat.le_mul_of_pos_left _ hmpos).trans (hr2.2.2.trans hvN)
    have hL : (Real.log (N : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast show 1 < N by omega)).ne'
    dsimp only [β₀, vaughanBeta]
    rw [ite_eq_left ⟨hRr, hrR, hr2.1⟩, ite_eq_left ⟨hRr, hrR, hr2.1, hrN⟩]
    field_simp
  change _ * _ * (∑ r ∈ S, β₀ r * Gf ε N k c (N - m * r)) =
    (Real.log (N : ℝ) : ℂ) * (_ * _ * (∑ r ∈ S, vaughanBeta ζ N R r * Gf ε N k c (N - m * r)))
  rw [hinner]
  ring

end KcSieveInterior

end
