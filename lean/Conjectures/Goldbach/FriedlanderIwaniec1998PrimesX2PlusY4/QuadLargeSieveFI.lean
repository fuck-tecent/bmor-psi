import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIRecursion

/-!
# Heath-Brown (1995) Quadratic Large Sieve for Friedlander-Iwaniec 1998

This module exports the full suite of Heath-Brown (1995) quadratic large sieve bounds
for Friedlander-Iwaniec (1998) Type II sums:
1. `heath_brown_quad_large_sieve` & `heath_brown_quad_large_sieve_bilinear` (re-exported from
   `QuadLargeSieveFIRecursion`): sharp Theorem 1 on odd squarefree integers.
2. `heath_brown_oddSqf_odd_bilinear`: sharp L² bound for `m ∈ oddSqf M`, general odd `n ∈ oddPos N`.
3. `heath_brown_odd_bilinear_l2`: sharp L² bound for general odd `m ∈ oddPos M`, `n ∈ oddPos N`.
4. `heath_brown_odd_bilinear_linf`: sharp L^∞ bound for general odd `m ∈ oddPos M`, `n ∈ oddPos N`.
5. `heath_brown_dyadic_bilinear`: dyadic `d ∈ oddSqfDyad D` vs `m ∈ oddSqf M` bilinear bound.
6. `jacobi_bilinear_gaussian_oddSqfDyad` & `jacobi_bilinear_div_im_middle_range`:
   middle-range (`d ∈ [N^(1/3 - ε), N^(2/3 + ε)]`) Gaussian / `d ∣ Im(star z₁ * z₂)` bilinear bounds.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 1: Elementary helpers for odd squarefree-square splitting -/

/-- For odd `s ≥ 1` and any `m : ℕ`, `jacobiSym (m : ℤ) (s ^ 2) = if Nat.Coprime m s then 1 else 0`. -/
lemma jacobiSym_sq_right_eq_ite {m s : ℕ} (hs : Odd s) :
    jacobiSym (m : ℤ) (s ^ 2) = if Nat.Coprime m s then 1 else 0 := by
  have hs_pos : 0 < s := by rcases hs with ⟨t, rfl⟩; omega
  have : NeZero s := ⟨hs_pos.ne'⟩
  have hsq : jacobiSym (m : ℤ) (s ^ 2) = jacobiSym (m : ℤ) s ^ 2 := by
    rw [sq, sq, jacobiSym.mul_right]
  rw [hsq]
  split_ifs with hcop
  · have hcopZ : Int.gcd (m : ℤ) s = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    exact jacobiSym.sq_one hcopZ
  · have h0 : jacobiSym (m : ℤ) s = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hgcd
      exact hcop (by rwa [Int.gcd_natCast_natCast] at hgcd)
    rw [h0]; norm_num

/-- Möbius indicator of coprimality `Nat.Coprime m s` over `d ∈ s.divisors`. -/
lemma sum_moebius_dvd_eq_coprime_ite {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ m then (1 : ℂ) else 0)) =
      if Nat.Coprime m s then (1 : ℂ) else 0 := by
  have hgcd_pos : 0 < Nat.gcd m s := Nat.gcd_pos_of_pos_left s hm
  have hsub : (Nat.gcd m s).divisors ⊆ s.divisors :=
    Nat.divisors_subset_of_dvd hs.ne' (Nat.gcd_dvd_right m s)
  have hfilt : s.divisors.filter (fun d => d ∣ m) = (Nat.gcd m s).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hds, _⟩, hdm⟩
      exact ⟨Nat.dvd_gcd hdm hds, hgcd_pos.ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right m s), hs.ne'⟩, hdg.trans (Nat.gcd_dvd_left m s)⟩
  have hsum : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ m then (1 : ℂ) else 0)) =
      ∑ d ∈ (Nat.gcd m s).divisors, (ArithmeticFunction.moebius d : ℂ) := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> ring)
  rw [hsum]
  have hmoeb : (∑ d ∈ (Nat.gcd m s).divisors, ArithmeticFunction.moebius d) =
      if Nat.gcd m s = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hcast : (∑ d ∈ (Nat.gcd m s).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((∑ d ∈ (Nat.gcd m s).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hmoeb]
  unfold Nat.Coprime
  split_ifs <;> simp

/-- Bijection between `oddPos N` and pairs `(s, n₀)` with `s ∈ oddPos (Nat.sqrt N)` and
`n₀ ∈ oddSqf (N / s ^ 2)` via `(s, n₀) ↦ n₀ * s ^ 2`. -/
lemma sum_oddPos_sqf_sq_split {α : Type*} [AddCommMonoid α] (N : ℕ) (F : ℕ → α) :
    (∑ n ∈ oddPos N, F n) =
      ∑ s ∈ oddPos (Nat.sqrt N), ∑ n₀ ∈ oddSqf (N / s ^ 2), F (n₀ * s ^ 2) := by
  have hsig : (∑ s ∈ oddPos (Nat.sqrt N), ∑ n₀ ∈ oddSqf (N / s ^ 2), F (n₀ * s ^ 2)) =
      ∑ p ∈ (oddPos (Nat.sqrt N)).sigma (fun s => oddSqf (N / s ^ 2)), F (p.2 * p.1 ^ 2) :=
    (Finset.sum_sigma (oddPos (Nat.sqrt N)) (fun s => oddSqf (N / s ^ 2))
      (fun (p : Σ _s : ℕ, ℕ) => F (p.2 * p.1 ^ 2))).symm
  rw [hsig]
  symm
  refine Finset.sum_bij (fun (p : Σ _s : ℕ, ℕ) _ => p.2 * p.1 ^ 2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s, n₀⟩ hp
    simp only [Finset.mem_sigma, oddPos, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hs1, hs_le⟩, hs_odd⟩, ⟨⟨hn0_1, hn0_le⟩, hn0_odd, _⟩⟩
    have hs2_pos : 0 < s ^ 2 := by positivity
    have hmul_le : n₀ * s ^ 2 ≤ N :=
      (Nat.mul_le_mul_right (s ^ 2) hn0_le).trans (Nat.div_mul_le_self N (s ^ 2))
    exact ⟨⟨Nat.mul_pos hn0_1 hs2_pos, hmul_le⟩, hn0_odd.mul (hs_odd.pow)⟩
  · rintro ⟨s₁, n₁⟩ hp₁ ⟨s₂, n₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, oddPos, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have hodd : Odd (n₁ * s₁ ^ 2) := hp₁.2.2.1.mul hp₁.1.2.pow
    obtain ⟨p₀, _, huniq⟩ := nat_odd_unique_sqf_sq hodd
    have h1 : (n₁, s₁) = p₀ := huniq (n₁, s₁) ⟨hp₁.2.2.1, hp₁.2.2.2, hp₁.1.2, rfl⟩
    have h2 : (n₂, s₂) = p₀ := huniq (n₂, s₂) ⟨hp₂.2.2.1, hp₂.2.2.2, hp₂.1.2, heq⟩
    have hpair : (n₁, s₁) = (n₂, s₂) := h1.trans h2.symm
    have hs_eq : s₁ = s₂ := congrArg Prod.snd hpair
    have hn_eq : n₁ = n₂ := congrArg Prod.fst hpair
    subst hs_eq; subst hn_eq; rfl
  · intro n hn
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨n₀, s⟩, ⟨hn0_odd, hn0_sqf, hs_odd, hrep⟩, _⟩ := nat_odd_unique_sqf_sq hn.2
    have hn0_pos : 1 ≤ n₀ := by rcases hn0_odd with ⟨t, rfl⟩; omega
    have hs_pos : 1 ≤ s := by rcases hs_odd with ⟨t, rfl⟩; omega
    have hs2_le : s ^ 2 ≤ N := by
      calc s ^ 2 = 1 * s ^ 2 := (one_mul _).symm
        _ ≤ n₀ * s ^ 2 := Nat.mul_le_mul_right _ hn0_pos
        _ = n := hrep.symm
        _ ≤ N := hn.1.2
    have hs_le_sqrt : s ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hs2_le)
    have hn0_le_div : n₀ ≤ N / s ^ 2 :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (hrep.symm ▸ hn.1.2)
    refine ⟨⟨s, n₀⟩, ?_, hrep.symm⟩
    simp only [Finset.mem_sigma, oddPos, oddSqf, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hs_pos, hs_le_sqrt⟩, hs_odd⟩, ⟨⟨hn0_pos, hn0_le_div⟩, hn0_odd, hn0_sqf⟩⟩

/-- Finite harmonic-square bound: `∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2`. -/
lemma sum_oddPos_inv_sq_le_two (K : ℕ) :
    (∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 := by
  have hsub : oddPos K ⊆ (Finset.range K).image Nat.succ := by
    intro s hs
    simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hs
    exact Finset.mem_image.mpr ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hdom : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
      (fun k => by simp [one_div])
  calc ∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ) ^ 2
      ≤ ∑ s ∈ (Finset.range K).image Nat.succ, (1 : ℝ) / (s : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        hdom.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
    _ ≤ 2 := tsum_inv_succ_sq_le_two

/-- Finite harmonic bound: `∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ) ≤ (Nat.log 2 K + 2 : ℝ)`. -/
lemma sum_oddPos_inv_le_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ)) ≤ (Nat.log 2 K + 1 : ℝ) := by
  have hsub : oddPos K ⊆ Finset.Icc 1 K := fun _ hs => by
    simp only [oddPos, Finset.mem_filter] at hs; exact hs.1
  calc ∑ s ∈ oddPos K, (1 : ℝ) / (s : ℝ)
      ≤ ∑ s ∈ Finset.Icc 1 K, (1 : ℝ) / (s : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range (Nat.log 2 K + 1),
          ∑ s ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ K), (1 : ℝ) / (s : ℝ) :=
        dyadic_Icc_partition hK _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 K + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        calc ∑ s ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ K), (1 : ℝ) / (s : ℝ)
            ≤ ∑ _s ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ K), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
              refine Finset.sum_le_sum (fun s hs => ?_)
              have hlo : 2 ^ j ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlo)
          _ = (((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ K)).card : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ j : ℕ) : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
              have hcard : ((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ K)).card ≤ 2 ^ j := by
                calc _ ≤ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).card := Finset.card_filter_le _ _
                  _ = 2 * 2 ^ j - 2 ^ j := Nat.card_Ico _ _
                  _ = 2 ^ j := by omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
    _ = (Nat.log 2 K + 1 : ℝ) := by simp

/-! ## Section 2: General odd integer variants of Heath-Brown (1995) Theorem 1 -/

/-- **Heath-Brown Quadratic Large Sieve for `oddSqf M × oddPos N` (L² form)**:
splits `n = n₀ s²` and removes `Coprime m s` via Möbius inversion + Cauchy-Schwarz. -/
theorem heath_brown_oddSqf_odd_bilinear {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a b : ℕ → ℂ,
      ‖∑ m ∈ oddSqf M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
        C * (((M : ℝ) * (N : ℝ)) ^ ε) *
          (Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
          Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hHB⟩ := heath_brown_quad_large_sieve_bilinear (ε := ε / 2) (by positivity)
  obtain ⟨C_div, hC_div_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨2 * C₀ * C_div, by positivity, fun M N hM hN a b => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  have hsum_a_nn : 0 ≤ ∑ m ∈ oddSqf M, ‖a m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Rewrite inner sum via `sum_oddPos_sqf_sq_split` and pull `s ∈ oddPos (Nat.sqrt N)` outside
  have hsplit_s :
      (∑ m ∈ oddSqf M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)) =
      ∑ s ∈ oddPos (Nat.sqrt N), ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ (oddSqf M).filter (fun m => d ∣ m), ∑ n₀ ∈ oddSqf (N / s ^ 2),
          a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) := by
    simp_rw [sum_oddPos_sqf_sq_split N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs_odd : Odd s := by simp only [oddPos, Finset.mem_filter] at hs; exact hs.2
    have hs_pos : 0 < s := by rcases hs_odd with ⟨t, rfl⟩; omega
    have : NeZero (s ^ 2) := ⟨by positivity⟩
    have hstep : ∀ m ∈ oddSqf M,
        (∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) (n₀ * s ^ 2) : ℂ)) =
        ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (if d ∣ m then ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) else 0) := by
      intro m hm
      have hm_pos : 0 < m := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
      have hj : ∀ n₀ ∈ oddSqf (N / s ^ 2), (jacobiSym (m : ℤ) (n₀ * s ^ 2) : ℂ) =
          (if Nat.Coprime m s then (1 : ℂ) else 0) * (jacobiSym (m : ℤ) n₀ : ℂ) := fun n₀ hn₀ => by
        have hn0_pos : 0 < n₀ := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn₀; exact hn₀.1.1
        have : NeZero n₀ := ⟨hn0_pos.ne'⟩
        rw [jacobiSym.mul_right, jacobiSym_sq_right_eq_ite hs_odd]; push_cast
        split_ifs <;> ring
      calc ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) (n₀ * s ^ 2) : ℂ)
          = (if Nat.Coprime m s then (1 : ℂ) else 0) *
              ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n₀ hn₀ => by rw [hj n₀ hn₀]; ring)
        _ = (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ m then (1 : ℂ) else 0)) *
              ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) := by
            rw [sum_moebius_dvd_eq_coprime_ite hm_pos hs_pos]
        _ = _ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> ring)
    calc ∑ m ∈ oddSqf M, ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) (n₀ * s ^ 2) : ℂ)
        = ∑ m ∈ oddSqf M, ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) *
            (if d ∣ m then ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) else 0) :=
          Finset.sum_congr rfl hstep
      _ = ∑ d ∈ s.divisors, ∑ m ∈ oddSqf M, (ArithmeticFunction.moebius d : ℂ) *
            (if d ∣ m then ∑ n₀ ∈ oddSqf (N / s ^ 2), a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ m ∈ (oddSqf M).filter (fun m => d ∣ m), ∑ n₀ ∈ oddSqf (N / s ^ 2),
              a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_filter]
  -- Bound each (s, d) slice via `heath_brown_quad_large_sieve_bilinear`
  have hsd_bd : ∀ s ∈ oddPos (Nat.sqrt N), ∀ d ∈ s.divisors,
      ‖(ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ (oddSqf M).filter (fun m => d ∣ m), ∑ n₀ ∈ oddSqf (N / s ^ 2),
          a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ)‖ ≤
      C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
        Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2) := by
    intro s hs d hd
    have hs_mem : s ∈ Finset.Icc 1 (Nat.sqrt N) ∧ Odd s := by
      simp only [oddPos, Finset.mem_filter] at hs; exact hs
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs_mem.1).1
    have hs_le : s ≤ Nat.sqrt N := (Finset.mem_Icc.mp hs_mem.1).2
    have hs2_le : s ^ 2 ≤ N := by simpa [sq] using Nat.le_sqrt.mp hs_le
    have hNs_ge1 : 1 ≤ N / s ^ 2 := Nat.div_pos hs2_le (by positivity)
    have hd_dvd : d ∣ s := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hs_pos
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact_mod_cast this
    by_cases hMd : M / d = 0
    · have hEmpty : (oddSqf M).filter (fun m => d ∣ m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_sqf, hdm⟩
        have hm_rng : 1 ≤ m ∧ m ≤ M := by
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm_sqf; exact hm_sqf.1
        have : 1 ≤ M / d := Nat.div_pos ((Nat.le_of_dvd hm_rng.1 hdm).trans hm_rng.2) hd_pos
        omega
      rw [hEmpty]; simp; positivity
    have hMd_ge1 : 1 ≤ M / d := Nat.pos_of_ne_zero hMd
    let a' : ℕ → ℂ := fun m' => if d * m' ∈ (oddSqf M).filter (fun m => d ∣ m) then a (d * m') else 0
    let b' : ℕ → ℂ := fun n₀ => b (n₀ * s ^ 2) * (jacobiSym (d : ℤ) n₀ : ℂ)
    have hbij :
        (∑ m ∈ (oddSqf M).filter (fun m => d ∣ m), ∑ n₀ ∈ oddSqf (N / s ^ 2),
          a m * b (n₀ * s ^ 2) * (jacobiSym (m : ℤ) n₀ : ℂ)) =
        ∑ m' ∈ oddSqf (M / d), ∑ n₀ ∈ oddSqf (N / s ^ 2), a' m' * b' n₀ * (jacobiSym (m' : ℤ) n₀ : ℂ) := by
      have himg_sub : ((oddSqf M).filter (fun m => d ∣ m)).image (fun m => m / d) ⊆ oddSqf (M / d) := by
        intro m' hm'
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hm_sqf, hdm⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm_sqf ⊢
        have hdmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hm_sqf.1.1 hdm) hd_pos, Nat.div_le_div_right hm_sqf.1.2⟩,
          (Nat.odd_mul.mp (hdmul.symm ▸ hm_sqf.2.1)).2, Squarefree.of_mul_right (hdmul.symm ▸ hm_sqf.2.2)⟩
      symm
      rw [← Finset.sum_subset himg_sub (fun m' _ hnot => by
        have hnot_m : ¬ (d * m' ∈ (oddSqf M).filter (fun m => d ∣ m)) := fun hm =>
          hnot (Finset.mem_image.mpr ⟨d * m', hm, Nat.mul_div_cancel_left m' hd_pos⟩)
        dsimp only [a']; rw [if_neg hnot_m]; simp)]
      rw [Finset.sum_image (fun x hx y hy hxy => by
        have hx' := Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
        have hy' := Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
        rw [← hx', ← hy', hxy])]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
      have hdmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      refine Finset.sum_congr rfl (fun n₀ _ => ?_)
      dsimp only [a', b']
      rw [hdmul, if_pos hm]
      have hj : (jacobiSym (m : ℤ) n₀ : ℂ) =
          (jacobiSym (d : ℤ) n₀ : ℂ) * (jacobiSym ((m / d : ℕ) : ℤ) n₀ : ℂ) := by
        have : (m : ℤ) = (d : ℤ) * ((m / d : ℕ) : ℤ) := by exact_mod_cast hdmul.symm
        rw [this, jacobiSym.mul_left]; push_cast; rfl
      rw [hj]; ring
    have ha'_le : (∑ m' ∈ oddSqf (M / d), ‖a' m'‖ ^ 2) ≤ ∑ m ∈ oddSqf M, ‖a m‖ ^ 2 := by
      have himg : ((oddSqf (M / d)).filter (fun m' => d * m' ∈ (oddSqf M).filter (fun m => d ∣ m))).image
          (fun m' => d * m') ⊆ oddSqf M := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m', hm', rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm').2).1
      calc ∑ m' ∈ oddSqf (M / d), ‖a' m'‖ ^ 2
          = ∑ m' ∈ (oddSqf (M / d)).filter (fun m' => d * m' ∈ (oddSqf M).filter (fun m => d ∣ m)), ‖a (d * m')‖ ^ 2 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun m' _ => by dsimp only [a']; split_ifs <;> simp)
        _ = ∑ x ∈ ((oddSqf (M / d)).filter (fun m' => d * m' ∈ (oddSqf M).filter (fun m => d ∣ m))).image (fun m' => d * m'),
              ‖a x‖ ^ 2 := by
            rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd_pos hxy)]
        _ ≤ ∑ m ∈ oddSqf M, ‖a m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have hb'_le : (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b' n₀‖ ^ 2) ≤ ∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2 := by
      refine Finset.sum_le_sum (fun n₀ _ => ?_)
      dsimp only [b']; rw [norm_mul, mul_pow]
      have hj : ‖(jacobiSym (d : ℤ) n₀ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        rcases jacobiSym.trichotomy (d : ℤ) n₀ with h | h | h <;> simp [h]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hj) (sq_nonneg _)).trans_eq (mul_one _)
    have hhb := hHB (M / d) (N / s ^ 2) hMd_ge1 hNs_ge1 a' b'
    rw [norm_mul, hbij]
    refine (mul_le_mul hmu hhb (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    have hMd_le : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M d
    have hNs_le : ((N / s ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (s ^ 2)
    have hNs_le_N : ((N / s ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N (s ^ 2)
    have hsqrt_Ns : Real.sqrt ((N / s ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / (s : ℝ) := by
      calc Real.sqrt ((N / s ^ 2 : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / (s : ℝ) ^ 2) := Real.sqrt_le_sqrt hNs_le
        _ = Real.sqrt (N : ℝ) / Real.sqrt ((s : ℝ) ^ 2) := Real.sqrt_div hN_pos.le _
        _ = Real.sqrt (N : ℝ) / (s : ℝ) := by rw [Real.sqrt_sq (by positivity)]
    have hsqrt_Md : Real.sqrt ((M / d : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hMd_le
    have hrpow_le : (((M / d : ℕ) : ℝ) * ((N / s ^ 2 : ℕ) : ℝ)) ^ (ε / 2) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul hMd_le hNs_le_N (by positivity) hM_pos.le) (by positivity)
    have hsqrt_a := Real.sqrt_le_sqrt ha'_le
    have hsqrt_b := Real.sqrt_le_sqrt hb'_le
    gcongr
  -- Sum over d ∈ s.divisors and then s ∈ oddPos (Nat.sqrt N) using Cauchy-Schwarz
  have hsum_b_eq : (∑ s ∈ oddPos (Nat.sqrt N), ∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2) =
      ∑ n ∈ oddPos N, ‖b n‖ ^ 2 := (sum_oddPos_sqf_sq_split N (fun n => ‖b n‖ ^ 2)).symm
  have hs_div_bd : ∀ s ∈ oddPos (Nat.sqrt N),
      (s.divisors.card : ℝ) ≤ C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) := by
    intro s hs
    have hs_mem : 1 ≤ s ∧ s ≤ Nat.sqrt N := by
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hs; exact hs.1
    have hs_le_N : s ≤ N := hs_mem.2.trans (Nat.sqrt_le_self N)
    have h1 := hdiv s hs_mem.1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC_div_pos.le)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hs_le_N.trans (Nat.le_mul_of_pos_left N hM)) (by positivity)
  set Pref := C₀ * C_div * (((M : ℝ) * (N : ℝ)) ^ ε) * Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2)
  have hrpow_comb : (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) =
      ((M : ℝ) * (N : ℝ)) ^ ε := by
    rw [← Real.rpow_add hMN_pos, show ε / 2 + ε / 2 = ε by ring]
  have hcs_1 : (∑ s ∈ oddPos (Nat.sqrt N),
      Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ≤
      (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
    have hsq : (∑ s ∈ oddPos (Nat.sqrt N),
        (1 : ℝ) * Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ^ 2 ≤
        ((oddPos (Nat.sqrt N)).card : ℝ) * (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsq_eq : (∑ s ∈ oddPos (Nat.sqrt N), (Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ^ 2) =
          ∑ n ∈ oddPos N, ‖b n‖ ^ 2 := by
        rw [← hsum_b_eq]
        exact Finset.sum_congr rfl (fun s _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      rw [hsq_eq]
    have hcard_le : ((oddPos (Nat.sqrt N)).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (oddPos (Nat.sqrt N)).card ≤ Nat.sqrt N :=
        (Finset.card_le_card (fun _ h => by simp only [oddPos, Finset.mem_filter] at h; exact h.1)).trans
          (by simp [Nat.card_Icc])
      exact (by exact_mod_cast h1 : ((oddPos (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)))
    have hsqrt_sqrt : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
    simp_rw [one_mul] at hsq
    calc _ ≤ Real.sqrt (((oddPos (Nat.sqrt N)).card : ℝ) * ∑ n ∈ oddPos N, ‖b n‖ ^ 2) :=
          Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt ((oddPos (Nat.sqrt N)).card : ℝ) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (Real.sqrt_nonneg _)
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by rw [hsqrt_sqrt]
  have hcs_inv : (∑ s ∈ oddPos (Nat.sqrt N),
      ((1 : ℝ) / (s : ℝ)) * Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ≤
      2 * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
    have hsq : (∑ s ∈ oddPos (Nat.sqrt N),
        ((1 : ℝ) / (s : ℝ)) * Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ^ 2 ≤
        2 * (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have h1 : (∑ s ∈ oddPos (Nat.sqrt N), ((1 : ℝ) / (s : ℝ)) ^ 2) ≤ 2 := by
        simpa [div_pow, one_pow] using sum_oddPos_inv_sq_le_two (Nat.sqrt N)
      have h2 : (∑ s ∈ oddPos (Nat.sqrt N), (Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) ^ 2) =
          ∑ n ∈ oddPos N, ‖b n‖ ^ 2 := by
        rw [← hsum_b_eq]
        exact Finset.sum_congr rfl (fun s _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc _ ≤ Real.sqrt (2 * ∑ n ∈ oddPos N, ‖b n‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt 2 * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  rw [hsplit_s]
  calc ‖∑ s ∈ oddPos (Nat.sqrt N), ∑ d ∈ s.divisors, _‖
      ≤ ∑ s ∈ oddPos (Nat.sqrt N), ∑ d ∈ s.divisors, ‖_‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ s ∈ oddPos (Nat.sqrt N),
          Pref * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
            Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2) := by
        refine Finset.sum_le_sum (fun s hs => ?_)
        refine (Finset.sum_le_sum (fun d hd => hsd_bd s hs d hd)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (s.divisors.card : ℝ) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
                (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
                Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) *
                Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2))
            ≤ (C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
                (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
                Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) *
                Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (hs_div_bd s hs) (by positivity)
          _ = C₀ * C_div * ((((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) *
                Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) *
                (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
                Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2) := by ring
          _ = Pref * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) / (s : ℝ)) *
                Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2) := by rw [hrpow_comb]
    _ = Pref * Real.sqrt (M : ℝ) * (∑ s ∈ oddPos (Nat.sqrt N),
            Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) +
        Pref * Real.sqrt (N : ℝ) * (∑ s ∈ oddPos (Nat.sqrt N),
            ((1 : ℝ) / (s : ℝ)) * Real.sqrt (∑ n₀ ∈ oddSqf (N / s ^ 2), ‖b (n₀ * s ^ 2)‖ ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ => by ring)
    _ ≤ Pref * Real.sqrt (M : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2)) +
        Pref * Real.sqrt (N : ℝ) * (2 * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hcs_1 (by positivity : 0 ≤ Pref * Real.sqrt (M : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hcs_inv (by positivity : 0 ≤ Pref * Real.sqrt (N : ℝ))
        linarith
    _ ≤ 2 * Pref * (Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
          Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
        have hnn : 0 ≤ Pref * Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
          positivity
        linarith
    _ = _ := by dsimp only [Pref]; ring

/-- **Heath-Brown Quadratic Large Sieve for general odd integers `oddPos M × oddPos N` (L² form)**:
splits `m = m₀ r²`, removes `Coprime r n` via Möbius inversion, and applies `heath_brown_oddSqf_odd_bilinear`. -/
theorem heath_brown_odd_bilinear_l2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a b : ℕ → ℂ,
      ‖∑ m ∈ oddPos M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
        C * (((M : ℝ) * (N : ℝ)) ^ ε) *
          (Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) + (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ)) *
          Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hSO⟩ := heath_brown_oddSqf_odd_bilinear (ε := ε / 2) (by positivity)
  obtain ⟨C_div, hC_div_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨2 * C₀ * C_div, by positivity, fun M N hM hN a b => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  -- Split `m = m₀ * r²`
  have hsplit_r :
      (∑ m ∈ oddPos M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)) =
      ∑ r ∈ oddPos (Nat.sqrt M), ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n ∈ (oddPos N).filter (fun n => d ∣ n),
          a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ) := by
    rw [sum_oddPos_sqf_sq_split M]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr_odd : Odd r := by simp only [oddPos, Finset.mem_filter] at hr; exact hr.2
    have hr_pos : 0 < r := by rcases hr_odd with ⟨t, rfl⟩; omega
    have hstep : ∀ m₀ ∈ oddSqf (M / r ^ 2),
        (∑ n ∈ oddPos N, a (m₀ * r ^ 2) * b n * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ)) =
        ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ (oddPos N).filter (fun n => d ∣ n), a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ) := by
      intro m₀ _
      have hj : ∀ n ∈ oddPos N,
          (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) =
          (if Nat.Coprime n r then (1 : ℂ) else 0) * (jacobiSym (m₀ : ℤ) n : ℂ) := fun n hn => by
        have hn_odd : Odd n := by simp only [oddPos, Finset.mem_filter] at hn; exact hn.2
        have hn_pos : 0 < n := by rcases hn_odd with ⟨t, rfl⟩; omega
        have : NeZero n := ⟨hn_pos.ne'⟩
        have hcast : ((m₀ * r ^ 2 : ℕ) : ℤ) = (m₀ : ℤ) * ((r : ℤ) ^ 2) := by push_cast; ring
        rw [hcast, jacobiSym.mul_left]
        have hr2 : jacobiSym ((r : ℤ) ^ 2) n = if Nat.Coprime n r then 1 else 0 := by
          rw [sq, jacobiSym.mul_left, ← sq]
          split_ifs with hcop
          · exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop.symm)
          · have h0 : jacobiSym (r : ℤ) n = 0 := by
              rw [jacobiSym.eq_zero_iff_not_coprime]
              intro hgcd; exact hcop (Nat.Coprime.symm (by rwa [Int.gcd_natCast_natCast] at hgcd))
            rw [h0]; norm_num
        rw [hr2]; push_cast; split_ifs <;> ring
      calc ∑ n ∈ oddPos N, a (m₀ * r ^ 2) * b n * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ)
          = ∑ n ∈ oddPos N, (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ n then (1 : ℂ) else 0)) *
              (a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ)) := by
            refine Finset.sum_congr rfl (fun n hn => ?_)
            have hn_pos : 0 < n := by simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hn; exact hn.1.1
            rw [hj n hn, sum_moebius_dvd_eq_coprime_ite hn_pos hr_pos]; ring
        _ = ∑ n ∈ oddPos N, ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
              (if d ∣ n then a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> ring)
        _ = ∑ d ∈ r.divisors, ∑ n ∈ oddPos N, (ArithmeticFunction.moebius d : ℂ) *
              (if d ∣ n then a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ) else 0) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl (fun d _ => by rw [← Finset.mul_sum, Finset.sum_filter])
    calc ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n ∈ oddPos N, _
        = ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ d ∈ r.divisors, _ := Finset.sum_congr rfl hstep
      _ = ∑ d ∈ r.divisors, ∑ m₀ ∈ oddSqf (M / r ^ 2), _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  -- Bound each (r, d) slice via `heath_brown_oddSqf_odd_bilinear`
  have hrd_bd : ∀ r ∈ oddPos (Nat.sqrt M), ∀ d ∈ r.divisors,
      ‖(ArithmeticFunction.moebius d : ℂ) *
        ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n ∈ (oddPos N).filter (fun n => d ∣ n),
          a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ)‖ ≤
      C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
        ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
        Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) *
        Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) := by
    intro r hr d hd
    have hr_mem : r ∈ Finset.Icc 1 (Nat.sqrt M) ∧ Odd r := by
      simp only [oddPos, Finset.mem_filter] at hr; exact hr
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_mem.1).1
    have hr_le : r ≤ Nat.sqrt M := (Finset.mem_Icc.mp hr_mem.1).2
    have hr2_le : r ^ 2 ≤ M := by simpa [sq] using Nat.le_sqrt.mp hr_le
    have hMr_ge1 : 1 ≤ M / r ^ 2 := Nat.div_pos hr2_le (by positivity)
    have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hr_pos
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact_mod_cast this
    by_cases hNd : N / d = 0
    · have hEmpty : (oddPos N).filter (fun n => d ∣ n) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_odd, hdn⟩
        have hn_rng : 1 ≤ n ∧ n ≤ N := by
          simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hn_odd; exact hn_odd.1
        have : 1 ≤ N / d := Nat.div_pos ((Nat.le_of_dvd hn_rng.1 hdn).trans hn_rng.2) hd_pos
        omega
      rw [hEmpty]; simp; positivity
    have hNd_ge1 : 1 ≤ N / d := Nat.pos_of_ne_zero hNd
    let a' : ℕ → ℂ := fun m₀ => a (m₀ * r ^ 2) * (jacobiSym (m₀ : ℤ) d : ℂ)
    let b' : ℕ → ℂ := fun n' => if d * n' ∈ (oddPos N).filter (fun n => d ∣ n) then b (d * n') else 0
    have hbij :
        (∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n ∈ (oddPos N).filter (fun n => d ∣ n),
          a (m₀ * r ^ 2) * b n * (jacobiSym (m₀ : ℤ) n : ℂ)) =
        ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n' ∈ oddPos (N / d), a' m₀ * b' n' * (jacobiSym (m₀ : ℤ) n' : ℂ) := by
      refine Finset.sum_congr rfl (fun m₀ _ => ?_)
      have himg_sub : ((oddPos N).filter (fun n => d ∣ n)).image (fun n => n / d) ⊆ oddPos (N / d) := by
        intro n' hn'
        rcases Finset.mem_image.mp hn' with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hn_odd, hdn⟩
        simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hn_odd ⊢
        have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hn_odd.1.1 hdn) hd_pos, Nat.div_le_div_right hn_odd.1.2⟩,
          (Nat.odd_mul.mp (hdmul.symm ▸ hn_odd.2)).2⟩
      symm
      rw [← Finset.sum_subset himg_sub (fun n' _ hnot => by
        have hnot_n : ¬ (d * n' ∈ (oddPos N).filter (fun n => d ∣ n)) := fun hn =>
          hnot (Finset.mem_image.mpr ⟨d * n', hn, Nat.mul_div_cancel_left n' hd_pos⟩)
        dsimp only [b']; rw [if_neg hnot_n]; simp)]
      rw [Finset.sum_image (fun x hx y hy hxy => by
        have hx' := Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
        have hy' := Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
        rw [← hx', ← hy', hxy])]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hdn : d ∣ n := (Finset.mem_filter.mp hn).2
      have hn_pos : 0 < n := by
        have h1 := (Finset.mem_filter.mp hn).1
        simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at h1; exact h1.1.1
      have : NeZero (n / d) := ⟨(Nat.div_pos (Nat.le_of_dvd hn_pos hdn) hd_pos).ne'⟩
      have : NeZero d := ⟨hd_pos.ne'⟩
      have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      dsimp only [a', b']; rw [hdmul, if_pos hn]
      have hj : (jacobiSym (m₀ : ℤ) n : ℂ) =
          (jacobiSym (m₀ : ℤ) d : ℂ) * (jacobiSym (m₀ : ℤ) (n / d) : ℂ) := by
        conv_lhs => rw [← hdmul]
        rw [jacobiSym.mul_right]; push_cast; rfl
      rw [hj]; ring
    have ha'_le : (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a' m₀‖ ^ 2) ≤ ∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2 := by
      refine Finset.sum_le_sum (fun m₀ _ => ?_)
      dsimp only [a']; rw [norm_mul, mul_pow]
      have hj : ‖(jacobiSym (m₀ : ℤ) d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        rcases jacobiSym.trichotomy (m₀ : ℤ) d with h | h | h <;> simp [h]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hj) (sq_nonneg _)).trans_eq (mul_one _)
    have hb'_le : (∑ n' ∈ oddPos (N / d), ‖b' n'‖ ^ 2) ≤ ∑ n ∈ oddPos N, ‖b n‖ ^ 2 := by
      have himg : ((oddPos (N / d)).filter (fun n' => d * n' ∈ (oddPos N).filter (fun n => d ∣ n))).image
          (fun n' => d * n') ⊆ oddPos N := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n', hn', rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn').2).1
      calc ∑ n' ∈ oddPos (N / d), ‖b' n'‖ ^ 2
          = ∑ n' ∈ (oddPos (N / d)).filter (fun n' => d * n' ∈ (oddPos N).filter (fun n => d ∣ n)), ‖b (d * n')‖ ^ 2 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun n' _ => by dsimp only [b']; split_ifs <;> simp)
        _ = ∑ x ∈ ((oddPos (N / d)).filter (fun n' => d * n' ∈ (oddPos N).filter (fun n => d ∣ n))).image (fun n' => d * n'),
              ‖b x‖ ^ 2 := by
            rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd_pos hxy)]
        _ ≤ ∑ n ∈ oddPos N, ‖b n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have hso := hSO (M / r ^ 2) (N / d) hMr_ge1 hNd_ge1 a' b'
    rw [norm_mul, hbij]
    refine (mul_le_mul hmu hso (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    have hMr_le : ((M / r ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (r : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M (r ^ 2)
    have hMr_le_M : ((M / r ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M (r ^ 2)
    have hNd_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N d
    have hsqrt_Mr : Real.sqrt ((M / r ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) / (r : ℝ) := by
      calc Real.sqrt ((M / r ^ 2 : ℕ) : ℝ) ≤ Real.sqrt ((M : ℝ) / (r : ℝ) ^ 2) := Real.sqrt_le_sqrt hMr_le
        _ = Real.sqrt (M : ℝ) / Real.sqrt ((r : ℝ) ^ 2) := Real.sqrt_div hM_pos.le _
        _ = Real.sqrt (M : ℝ) / (r : ℝ) := by rw [Real.sqrt_sq (by positivity)]
    have hsqrt_Nd : Real.sqrt ((N / d : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNd_le
    have hNd_q : ((N / d : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hNd_le (by norm_num)
    have hrpow_le : (((M / r ^ 2 : ℕ) : ℝ) * ((N / d : ℕ) : ℝ)) ^ (ε / 2) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul hMr_le_M hNd_le (by positivity) hM_pos.le) (by positivity)
    have hsqrt_a := Real.sqrt_le_sqrt ha'_le
    have hsqrt_b := Real.sqrt_le_sqrt hb'_le
    gcongr
  -- Sum over d ∈ r.divisors and r ∈ oddPos (Nat.sqrt M) via Cauchy-Schwarz
  have hsum_a_eq : (∑ r ∈ oddPos (Nat.sqrt M), ∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) =
      ∑ m ∈ oddPos M, ‖a m‖ ^ 2 := (sum_oddPos_sqf_sq_split M (fun m => ‖a m‖ ^ 2)).symm
  have hr_div_bd : ∀ r ∈ oddPos (Nat.sqrt M),
      (r.divisors.card : ℝ) ≤ C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) := by
    intro r hr
    have hr_mem : 1 ≤ r ∧ r ≤ Nat.sqrt M := by
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hr; exact hr.1
    have hr_le_M : r ≤ M := hr_mem.2.trans (Nat.sqrt_le_self M)
    refine (hdiv r hr_mem.1).trans (mul_le_mul_of_nonneg_left ?_ hC_div_pos.le)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hr_le_M.trans (Nat.le_mul_of_pos_right M hN)) (by positivity)
  set Pref := C₀ * C_div * (((M : ℝ) * (N : ℝ)) ^ ε) * Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2)
  have hrpow_comb : (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) =
      ((M : ℝ) * (N : ℝ)) ^ ε := by
    rw [← Real.rpow_add hMN_pos, show ε / 2 + ε / 2 = ε by ring]
  have hcs_1 : (∑ r ∈ oddPos (Nat.sqrt M),
      Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ≤
      (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
    have hsq : (∑ r ∈ oddPos (Nat.sqrt M),
        (1 : ℝ) * Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ^ 2 ≤
        ((oddPos (Nat.sqrt M)).card : ℝ) * (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsq_eq : (∑ r ∈ oddPos (Nat.sqrt M), (Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ^ 2) =
          ∑ m ∈ oddPos M, ‖a m‖ ^ 2 := by
        rw [← hsum_a_eq]
        exact Finset.sum_congr rfl (fun r _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      rw [hsq_eq]
    have hcard_le : ((oddPos (Nat.sqrt M)).card : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have h1 : (oddPos (Nat.sqrt M)).card ≤ Nat.sqrt M :=
        (Finset.card_le_card (fun _ h => by simp only [oddPos, Finset.mem_filter] at h; exact h.1)).trans
          (by simp [Nat.card_Icc])
      exact (by exact_mod_cast h1 : ((oddPos (Nat.sqrt M)).card : ℝ) ≤ (Nat.sqrt M : ℝ)).trans
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le M : Nat.sqrt M ^ 2 ≤ M)))
    have hsqrt_sqrt : Real.sqrt (Real.sqrt (M : ℝ)) = (M : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]; norm_num
    simp_rw [one_mul] at hsq
    calc _ ≤ Real.sqrt (((oddPos (Nat.sqrt M)).card : ℝ) * ∑ m ∈ oddPos M, ‖a m‖ ^ 2) :=
          Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt ((oddPos (Nat.sqrt M)).card : ℝ) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (Real.sqrt (M : ℝ)) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (Real.sqrt_nonneg _)
      _ = (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by rw [hsqrt_sqrt]
  have hcs_inv : (∑ r ∈ oddPos (Nat.sqrt M),
      ((1 : ℝ) / (r : ℝ)) * Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ≤
      2 * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
    have hsq : (∑ r ∈ oddPos (Nat.sqrt M),
        ((1 : ℝ) / (r : ℝ)) * Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ^ 2 ≤
        2 * (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have h1 : (∑ r ∈ oddPos (Nat.sqrt M), ((1 : ℝ) / (r : ℝ)) ^ 2) ≤ 2 := by
        simpa [div_pow, one_pow] using sum_oddPos_inv_sq_le_two (Nat.sqrt M)
      have h2 : (∑ r ∈ oddPos (Nat.sqrt M), (Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) ^ 2) =
          ∑ m ∈ oddPos M, ‖a m‖ ^ 2 := by
        rw [← hsum_a_eq]
        exact Finset.sum_congr rfl (fun r _ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc _ ≤ Real.sqrt (2 * ∑ m ∈ oddPos M, ‖a m‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt 2 * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  rw [hsplit_r]
  calc ‖∑ r ∈ oddPos (Nat.sqrt M), ∑ d ∈ r.divisors, _‖
      ≤ ∑ r ∈ oddPos (Nat.sqrt M), ∑ d ∈ r.divisors, ‖_‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ r ∈ oddPos (Nat.sqrt M),
          Pref * ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
            Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        refine (Finset.sum_le_sum (fun d hd => hrd_bd r hr d hd)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (r.divisors.card : ℝ) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
                ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
                Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) *
                Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2))
            ≤ (C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) *
                ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
                Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) *
                Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (hr_div_bd r hr) (by positivity)
          _ = C₀ * C_div * ((((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) *
                Real.sqrt (∑ n ∈ oddPos N, ‖b n‖ ^ 2) *
                ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
                Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) := by ring
          _ = Pref * ((Real.sqrt (M : ℝ) / (r : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt (N : ℝ)) *
                Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2) := by rw [hrpow_comb]
    _ = Pref * Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (∑ r ∈ oddPos (Nat.sqrt M), ((1 : ℝ) / (r : ℝ)) * Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) +
        Pref * Real.sqrt (N : ℝ) *
          (∑ r ∈ oddPos (Nat.sqrt M), Real.sqrt (∑ m₀ ∈ oddSqf (M / r ^ 2), ‖a (m₀ * r ^ 2)‖ ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ Pref * Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) * (2 * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2)) +
        Pref * Real.sqrt (N : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hcs_inv (by positivity : 0 ≤ Pref * Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4))
        have h2 := mul_le_mul_of_nonneg_left hcs_1 (by positivity : 0 ≤ Pref * Real.sqrt (N : ℝ))
        linarith
    _ ≤ 2 * Pref * (Real.sqrt (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) + (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ)) *
          Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
        have hnn : 0 ≤ Pref * (M : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) * Real.sqrt (∑ m ∈ oddPos M, ‖a m‖ ^ 2) := by
          positivity
        linarith
    _ = _ := by dsimp only [Pref]; ring

/-- **Heath-Brown Quadratic Large Sieve for general odd integers (L^∞ sharp form)**:
when `‖a m‖ ≤ 1` and `‖b n‖ ≤ 1`, recovers the sharp `M √N + √M N` bound with zero square-factor loss. -/
theorem heath_brown_odd_bilinear_linf {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a b : ℕ → ℂ,
      (∀ m ∈ oddPos M, ‖a m‖ ≤ 1) → (∀ n ∈ oddPos N, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ oddPos M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
        C * (((M : ℝ) * (N : ℝ)) ^ ε) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hHB⟩ := heath_brown_quad_large_sieve_bilinear (ε := ε / 4) (by positivity)
  obtain ⟨C_div, hC_div_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε / 4) (by positivity)
  obtain ⟨C_log, hC_log_pos, hlog⟩ := nat_log2_add_one_le_rpow (ε := ε / 4) (by positivity)
  refine ⟨2 * C₀ * C_div ^ 2 * C_log, by positivity, fun M N hM hN a b ha hb => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  -- Split both m = m₀ r² and n = n₀ s²
  have hsplit_rs :
      (∑ m ∈ oddPos M, ∑ n ∈ oddPos N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)) =
      ∑ r ∈ oddPos (Nat.sqrt M), ∑ s ∈ oddPos (Nat.sqrt N),
        if Nat.Coprime r s then
          ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors,
            (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
              ∑ m₀ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀),
                ∑ n₀ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀),
                  a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym (m₀ : ℤ) n₀ : ℂ)
        else 0 := by
    rw [sum_oddPos_sqf_sq_split M]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    simp_rw [sum_oddPos_sqf_sq_split N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hr_odd : Odd r := by simp only [oddPos, Finset.mem_filter] at hr; exact hr.2
    have hs_odd : Odd s := by simp only [oddPos, Finset.mem_filter] at hs; exact hs.2
    have hr_pos : 0 < r := by rcases hr_odd with ⟨t, rfl⟩; omega
    have hs_pos : 0 < s := by rcases hs_odd with ⟨t, rfl⟩; omega
    have : NeZero (s ^ 2) := ⟨by positivity⟩
    have hjac_rs : ∀ m₀ ∈ oddSqf (M / r ^ 2), ∀ n₀ ∈ oddSqf (N / s ^ 2),
        (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) (n₀ * s ^ 2) : ℂ) =
        (if Nat.Coprime r s then (1 : ℂ) else 0) *
        (if Nat.Coprime m₀ s then (1 : ℂ) else 0) *
        (if Nat.Coprime n₀ r then (1 : ℂ) else 0) * (jacobiSym (m₀ : ℤ) n₀ : ℂ) := by
      intro m₀ _ n₀ hn₀
      have hn0_pos : 0 < n₀ := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn₀; exact hn₀.1.1
      have : NeZero n₀ := ⟨hn0_pos.ne'⟩
      have hcast : ((m₀ * r ^ 2 : ℕ) : ℤ) = (m₀ : ℤ) * ((r : ℤ) ^ 2) := by push_cast; ring
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_right, jacobiSym.mul_right,
        jacobiSym_sq_right_eq_ite hs_odd]
      have hr2_n0 : jacobiSym ((r : ℤ) ^ 2) n₀ = if Nat.Coprime n₀ r then 1 else 0 := by
        rw [sq, jacobiSym.mul_left, ← sq]
        split_ifs with hcop
        · exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop.symm)
        · have h0 : jacobiSym (r : ℤ) n₀ = 0 := by
            rw [jacobiSym.eq_zero_iff_not_coprime]
            intro hgcd; exact hcop (Nat.Coprime.symm (by rwa [Int.gcd_natCast_natCast] at hgcd))
          rw [h0]; norm_num
      have hr2_s2 : jacobiSym ((r : ℤ) ^ 2) (s ^ 2) = if Nat.Coprime r s then 1 else 0 := by
        have hcast2 : ((r : ℤ) ^ 2) = ((r ^ 2 : ℕ) : ℤ) := by push_cast; ring
        have hiff : Nat.Coprime (r ^ 2) s ↔ Nat.Coprime r s := Nat.coprime_pow_left_iff (by norm_num) r s
        rw [hcast2, jacobiSym_sq_right_eq_ite hs_odd]; simp only [hiff]
      rw [hr2_n0, hr2_s2]; push_cast; split_ifs <;> ring
    by_cases hcop_rs : Nat.Coprime r s
    · rw [if_pos hcop_rs]
      calc ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n₀ ∈ oddSqf (N / s ^ 2),
              a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) (n₀ * s ^ 2) : ℂ)
          = ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ n₀ ∈ oddSqf (N / s ^ 2),
              ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors,
                (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
                (if d₁ ∣ m₀ then if d₂ ∣ n₀ then a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym (m₀ : ℤ) n₀ : ℂ) else 0 else 0) := by
            refine Finset.sum_congr rfl (fun m₀ hm₀ => Finset.sum_congr rfl (fun n₀ hn₀ => ?_))
            have hm0_pos : 0 < m₀ := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm₀; exact hm₀.1.1
            have hn0_pos : 0 < n₀ := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn₀; exact hn₀.1.1
            rw [hjac_rs m₀ hm₀ n₀ hn₀, if_pos hcop_rs, one_mul,
              ← sum_moebius_dvd_eq_coprime_ite hm0_pos hs_pos,
              ← sum_moebius_dvd_eq_coprime_ite hn0_pos hr_pos]
            have hexp :
                (∑ d₁ ∈ s.divisors, (ArithmeticFunction.moebius d₁ : ℂ) * (if d₁ ∣ m₀ then (1 : ℂ) else 0)) *
                (∑ d₂ ∈ r.divisors, (ArithmeticFunction.moebius d₂ : ℂ) * (if d₂ ∣ n₀ then (1 : ℂ) else 0)) =
                ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors,
                  (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
                    (if d₁ ∣ m₀ then if d₂ ∣ n₀ then (1 : ℂ) else 0 else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun d₁ _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun d₂ _ => by split_ifs <;> ring)
            rw [hexp, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun d₁ _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun d₂ _ => by split_ifs <;> ring)
        _ = ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors,
              (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
                ∑ m₀ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀),
                  ∑ n₀ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀),
                    a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym (m₀ : ℤ) n₀ : ℂ) := by
            rw [Finset.sum_comm]
            calc ∑ n₀ ∈ oddSqf (N / s ^ 2), ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors, _
                = ∑ n₀ ∈ oddSqf (N / s ^ 2), ∑ d₁ ∈ s.divisors, ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ d₂ ∈ r.divisors, _ :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ d₁ ∈ s.divisors, ∑ n₀ ∈ oddSqf (N / s ^ 2), ∑ m₀ ∈ oddSqf (M / r ^ 2), ∑ d₂ ∈ r.divisors, _ :=
                  Finset.sum_comm
              _ = ∑ d₁ ∈ s.divisors, ∑ n₀ ∈ oddSqf (N / s ^ 2), ∑ d₂ ∈ r.divisors, ∑ m₀ ∈ oddSqf (M / r ^ 2), _ :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
              _ = ∑ d₁ ∈ s.divisors, ∑ d₂ ∈ r.divisors, ∑ n₀ ∈ oddSqf (N / s ^ 2), ∑ m₀ ∈ oddSqf (M / r ^ 2), _ :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = _ := by
                  refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ => ?_))
                  rw [Finset.sum_comm, Finset.mul_sum]
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun m₀ _ => ?_)
                  split_ifs with hdm
                  · rw [Finset.mul_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl (fun n₀ _ => by split_ifs <;> ring)
                  · simp
    · rw [if_neg hcop_rs]
      refine Finset.sum_eq_zero (fun m₀ hm₀ => Finset.sum_eq_zero (fun n₀ hn₀ => ?_))
      rw [hjac_rs m₀ hm₀ n₀ hn₀, if_neg hcop_rs]; ring
  -- Bound each (r, s, d₁, d₂) block via `heath_brown_quad_large_sieve_bilinear`
  have hblock_bd : ∀ r ∈ oddPos (Nat.sqrt M), ∀ s ∈ oddPos (Nat.sqrt N),
      ∀ d₁ ∈ s.divisors, ∀ d₂ ∈ r.divisors,
      ‖(ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
        ∑ m₀ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀),
          ∑ n₀ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀),
            a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym (m₀ : ℤ) n₀ : ℂ)‖ ≤
      C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
        ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
         Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2)) := by
    intro r hr s hs d₁ hd₁ d₂ hd₂
    have hr_mem : r ∈ Finset.Icc 1 (Nat.sqrt M) ∧ Odd r := by
      simp only [oddPos, Finset.mem_filter] at hr; exact hr
    have hs_mem : s ∈ Finset.Icc 1 (Nat.sqrt N) ∧ Odd s := by
      simp only [oddPos, Finset.mem_filter] at hs; exact hs
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_mem.1).1
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs_mem.1).1
    have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) hs_pos
    have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₂) hr_pos
    have hmu : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := fun d => by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact_mod_cast this
    set M' := (M / r ^ 2) / d₁
    set N' := (N / s ^ 2) / d₂
    by_cases hMN' : M' = 0 ∨ N' = 0
    · rcases hMN' with hM' | hN'
      · have hE : (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro m₀ hm₀
          rcases Finset.mem_filter.mp hm₀ with ⟨hm, hd⟩
          have hrng : 1 ≤ m₀ ∧ m₀ ≤ M / r ^ 2 := by
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
          have : 1 ≤ M' := Nat.div_pos ((Nat.le_of_dvd hrng.1 hd).trans hrng.2) hd1_pos
          omega
        rw [hE]; simp; positivity
      · have hE : (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro n₀ hn₀
          rcases Finset.mem_filter.mp hn₀ with ⟨hn, hd⟩
          have hrng : 1 ≤ n₀ ∧ n₀ ≤ N / s ^ 2 := by
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn; exact hn.1
          have : 1 ≤ N' := Nat.div_pos ((Nat.le_of_dvd hrng.1 hd).trans hrng.2) hd2_pos
          omega
        simp [hE]; positivity
    push_neg at hMN'
    have hM'_ge1 : 1 ≤ M' := Nat.pos_of_ne_zero hMN'.1
    have hN'_ge1 : 1 ≤ N' := Nat.pos_of_ne_zero hMN'.2
    let a' : ℕ → ℂ := fun m₁ =>
      if d₁ * m₁ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀) then
        a (d₁ * m₁ * r ^ 2) * (jacobiSym (m₁ : ℤ) d₂ : ℂ) else 0
    let b' : ℕ → ℂ := fun n₁ =>
      if d₂ * n₁ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀) then
        b (d₂ * n₁ * s ^ 2) * (jacobiSym (d₁ : ℤ) n₁ : ℂ) else 0
    have hbij :
        (∑ m₀ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀),
          ∑ n₀ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀),
            a (m₀ * r ^ 2) * b (n₀ * s ^ 2) * (jacobiSym (m₀ : ℤ) n₀ : ℂ)) =
        (jacobiSym (d₁ : ℤ) d₂ : ℂ) *
          ∑ m₁ ∈ oddSqf M', ∑ n₁ ∈ oddSqf N', a' m₁ * b' n₁ * (jacobiSym (m₁ : ℤ) n₁ : ℂ) := by
      have hsub1 : ((oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀)).image (fun m₀ => m₀ / d₁) ⊆ oddSqf M' := by
        intro m₁ hm₁
        rcases Finset.mem_image.mp hm₁ with ⟨m₀, hm₀, rfl⟩
        rcases Finset.mem_filter.mp hm₀ with ⟨hm, hd⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have hdmul : d₁ * (m₀ / d₁) = m₀ := Nat.mul_div_cancel' hd
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hd) hd1_pos, Nat.div_le_div_right hm.1.2⟩,
          (Nat.odd_mul.mp (hdmul.symm ▸ hm.2.1)).2, Squarefree.of_mul_right (hdmul.symm ▸ hm.2.2)⟩
      have hsub2 : ((oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀)).image (fun n₀ => n₀ / d₂) ⊆ oddSqf N' := by
        intro n₁ hn₁
        rcases Finset.mem_image.mp hn₁ with ⟨n₀, hn₀, rfl⟩
        rcases Finset.mem_filter.mp hn₀ with ⟨hn, hd⟩
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        have hdmul : d₂ * (n₀ / d₂) = n₀ := Nat.mul_div_cancel' hd
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hd) hd2_pos, Nat.div_le_div_right hn.1.2⟩,
          (Nat.odd_mul.mp (hdmul.symm ▸ hn.2.1)).2, Squarefree.of_mul_right (hdmul.symm ▸ hn.2.2)⟩
      symm
      rw [Finset.mul_sum, ← Finset.sum_subset hsub1 (fun m₁ _ hnot => by
        have hnf : ¬ (d₁ * m₁ ∈ (oddSqf (M / r ^ 2)).filter (fun m₀ => d₁ ∣ m₀)) := fun hm =>
          hnot (Finset.mem_image.mpr ⟨d₁ * m₁, hm, Nat.mul_div_cancel_left m₁ hd1_pos⟩)
        dsimp only [a']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image (fun x hx y hy hxy => by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy])]
      refine Finset.sum_congr rfl (fun m₀ hm₀ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_subset hsub2 (fun n₁ _ hnot => by
        have hnf : ¬ (d₂ * n₁ ∈ (oddSqf (N / s ^ 2)).filter (fun n₀ => d₂ ∣ n₀)) := fun hn =>
          hnot (Finset.mem_image.mpr ⟨d₂ * n₁, hn, Nat.mul_div_cancel_left n₁ hd2_pos⟩)
        dsimp only [b']; rw [if_neg hnf]; simp)]
      rw [Finset.sum_image (fun x hx y hy hxy => by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy])]
      refine Finset.sum_congr rfl (fun n₀ hn₀ => ?_)
      have hm_eq : d₁ * (m₀ / d₁) = m₀ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₀).2
      have hn_eq : d₂ * (n₀ / d₂) = n₀ := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₀).2
      have hn0_pos : 0 < n₀ := by
        have h := (Finset.mem_filter.mp hn₀).1
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1.1
      have : NeZero (n₀ / d₂) := ⟨(Nat.div_pos (Nat.le_of_dvd hn0_pos (Finset.mem_filter.mp hn₀).2) hd2_pos).ne'⟩
      have : NeZero d₂ := ⟨hd2_pos.ne'⟩
      dsimp only [a', b']; rw [hm_eq, hn_eq, if_pos hm₀, if_pos hn₀]
      have hj : (jacobiSym (m₀ : ℤ) n₀ : ℂ) =
          (jacobiSym (d₁ : ℤ) d₂ : ℂ) * (jacobiSym (d₁ : ℤ) (n₀ / d₂) : ℂ) *
          (jacobiSym ((m₀ / d₁ : ℕ) : ℤ) d₂ : ℂ) * (jacobiSym ((m₀ / d₁ : ℕ) : ℤ) (n₀ / d₂) : ℂ) := by
        have h1 : (m₀ : ℤ) = (d₁ : ℤ) * ((m₀ / d₁ : ℕ) : ℤ) := by exact_mod_cast hm_eq.symm
        conv_lhs => rw [h1, ← hn_eq]
        rw [jacobiSym.mul_left, jacobiSym.mul_right, jacobiSym.mul_right]; push_cast; ring
      rw [hj]; ring
    have ha'_norm : ∀ m₁ ∈ oddSqf M', ‖a' m₁‖ ^ 2 ≤ 1 := fun m₁ _ => by
      dsimp only [a']
      split_ifs with hmem
      · rw [norm_mul, mul_pow]
        have hm_mem := (Finset.mem_filter.mp hmem).1
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm_mem
        have hprod_mem : d₁ * m₁ * r ^ 2 ∈ oddPos M := by
          simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.mul_pos hm_mem.1.1 (by positivity),
            (Nat.mul_le_mul_right _ hm_mem.1.2).trans (Nat.div_mul_le_self M (r ^ 2))⟩,
            hm_mem.2.1.mul hr_mem.2.pow⟩
        have h1 : ‖a (d₁ * m₁ * r ^ 2)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ha _ hprod_mem)
        have hj : ‖(jacobiSym (m₁ : ℤ) d₂ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (m₁ : ℤ) d₂ with h | h | h <;> simp [h]
        have h2 : ‖(jacobiSym (m₁ : ℤ) d₂ : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj
        exact (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp
    have hb'_norm : ∀ n₁ ∈ oddSqf N', ‖b' n₁‖ ^ 2 ≤ 1 := fun n₁ _ => by
      dsimp only [b']
      split_ifs with hmem
      · rw [norm_mul, mul_pow]
        have hn_mem := (Finset.mem_filter.mp hmem).1
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn_mem
        have hprod_mem : d₂ * n₁ * s ^ 2 ∈ oddPos N := by
          simp only [oddPos, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.mul_pos hn_mem.1.1 (by positivity),
            (Nat.mul_le_mul_right _ hn_mem.1.2).trans (Nat.div_mul_le_self N (s ^ 2))⟩,
            hn_mem.2.1.mul hs_mem.2.pow⟩
        have h1 : ‖b (d₂ * n₁ * s ^ 2)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hb _ hprod_mem)
        have hj : ‖(jacobiSym (d₁ : ℤ) n₁ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (d₁ : ℤ) n₁ with h | h | h <;> simp [h]
        have h2 : ‖(jacobiSym (d₁ : ℤ) n₁ : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj
        exact (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp
    have ha'_l2 : Real.sqrt (∑ m₁ ∈ oddSqf M', ‖a' m₁‖ ^ 2) ≤ Real.sqrt (M' : ℝ) := by
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum ha'_norm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (oddSqf M').card ≤ M' :=
        (Finset.card_le_card (fun _ h => by simp only [oddSqf, Finset.mem_filter] at h; exact h.1)).trans
          (by simp [Nat.card_Icc])
      exact_mod_cast hcard
    have hb'_l2 : Real.sqrt (∑ n₁ ∈ oddSqf N', ‖b' n₁‖ ^ 2) ≤ Real.sqrt (N' : ℝ) := by
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum hb'_norm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (oddSqf N').card ≤ N' :=
        (Finset.card_le_card (fun _ h => by simp only [oddSqf, Finset.mem_filter] at h; exact h.1)).trans
          (by simp [Nat.card_Icc])
      exact_mod_cast hcard
    have hj12 : ‖(jacobiSym (d₁ : ℤ) d₂ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (d₁ : ℤ) d₂ with h | h | h <;> simp [h]
    have hM'_le : (M' : ℝ) ≤ (M : ℝ) / (r : ℝ) ^ 2 := by
      have h1 : M' ≤ M / r ^ 2 := Nat.div_le_self _ _
      exact (by exact_mod_cast h1 : (M' : ℝ) ≤ ((M / r ^ 2 : ℕ) : ℝ)).trans
        ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self M (r ^ 2)))
    have hN'_le : (N' : ℝ) ≤ (N : ℝ) / (s : ℝ) ^ 2 := by
      have h1 : N' ≤ N / s ^ 2 := Nat.div_le_self _ _
      exact (by exact_mod_cast h1 : (N' : ℝ) ≤ ((N / s ^ 2 : ℕ) : ℝ)).trans
        ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (s ^ 2)))
    have hsqrt_M' : Real.sqrt (M' : ℝ) ≤ Real.sqrt (M : ℝ) / (r : ℝ) := by
      calc Real.sqrt (M' : ℝ) ≤ Real.sqrt ((M : ℝ) / (r : ℝ) ^ 2) := Real.sqrt_le_sqrt hM'_le
        _ = Real.sqrt (M : ℝ) / (r : ℝ) := by rw [Real.sqrt_div hM_pos.le, Real.sqrt_sq (by positivity)]
    have hsqrt_N' : Real.sqrt (N' : ℝ) ≤ Real.sqrt (N : ℝ) / (s : ℝ) := by
      calc Real.sqrt (N' : ℝ) ≤ Real.sqrt ((N : ℝ) / (s : ℝ) ^ 2) := Real.sqrt_le_sqrt hN'_le
        _ = Real.sqrt (N : ℝ) / (s : ℝ) := by rw [Real.sqrt_div hN_pos.le, Real.sqrt_sq (by positivity)]
    have hrpow_le : ((M' : ℝ) * (N' : ℝ)) ^ (ε / 4) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 4) := by
      have hM'M : (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      have hN'N : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul hM'M hN'N (by positivity) hM_pos.le) (by positivity)
    have hhb := hHB M' N' hM'_ge1 hN'_ge1 a' b'
    rw [hbij, norm_mul, norm_mul, norm_mul]
    have hpref : ‖(ArithmeticFunction.moebius d₁ : ℂ)‖ * ‖(ArithmeticFunction.moebius d₂ : ℂ)‖ *
        ‖(jacobiSym (d₁ : ℤ) d₂ : ℂ)‖ ≤ 1 := by
      have h12 := mul_le_mul (hmu d₁) (hmu d₂) (norm_nonneg _) zero_le_one
      rw [one_mul] at h12
      exact (mul_le_mul h12 hj12 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hprod_sqrt :
        (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) * Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ) ≤
        (M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
        Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2) := by
      have h1 : (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) * Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ) =
          (M' : ℝ) * Real.sqrt (N' : ℝ) + Real.sqrt (M' : ℝ) * (N' : ℝ) := by
        have hMsq : Real.sqrt (M' : ℝ) * Real.sqrt (M' : ℝ) = (M' : ℝ) := Real.mul_self_sqrt (by positivity)
        have hNsq : Real.sqrt (N' : ℝ) * Real.sqrt (N' : ℝ) = (N' : ℝ) := Real.mul_self_sqrt (by positivity)
        calc (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) * Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ)
            = (Real.sqrt (M' : ℝ) * Real.sqrt (M' : ℝ)) * Real.sqrt (N' : ℝ) +
              Real.sqrt (M' : ℝ) * (Real.sqrt (N' : ℝ) * Real.sqrt (N' : ℝ)) := by ring
          _ = _ := by rw [hMsq, hNsq]
      rw [h1]
      have ht1 : (M' : ℝ) * Real.sqrt (N' : ℝ) ≤ (M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) := by
        calc (M' : ℝ) * Real.sqrt (N' : ℝ)
            ≤ ((M : ℝ) / (r : ℝ) ^ 2) * (Real.sqrt (N : ℝ) / (s : ℝ)) :=
              mul_le_mul hM'_le hsqrt_N' (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
      have ht2 : Real.sqrt (M' : ℝ) * (N' : ℝ) ≤ Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2) := by
        calc Real.sqrt (M' : ℝ) * (N' : ℝ)
            ≤ (Real.sqrt (M : ℝ) / (r : ℝ)) * ((N : ℝ) / (s : ℝ) ^ 2) :=
              mul_le_mul hsqrt_M' hN'_le (by positivity) (by positivity)
          _ = _ := by ring
      linarith
    calc _ = (‖(ArithmeticFunction.moebius d₁ : ℂ)‖ * ‖(ArithmeticFunction.moebius d₂ : ℂ)‖ *
                ‖(jacobiSym (d₁ : ℤ) d₂ : ℂ)‖) * ‖∑ m₁ ∈ oddSqf M', ∑ n₁ ∈ oddSqf N', _‖ := by ring
      _ ≤ 1 * (C₀ * (((M' : ℝ) * (N' : ℝ)) ^ (ε / 4)) * (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) *
            Real.sqrt (∑ m₁ ∈ oddSqf M', ‖a' m₁‖ ^ 2) * Real.sqrt (∑ n₁ ∈ oddSqf N', ‖b' n₁‖ ^ 2)) :=
          mul_le_mul hpref hhb (norm_nonneg _) zero_le_one
      _ ≤ C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
            ((Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) * Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ)) := by
          rw [one_mul]
          have h1 : C₀ * (((M' : ℝ) * (N' : ℝ)) ^ (ε / 4)) * (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) *
              Real.sqrt (∑ m₁ ∈ oddSqf M', ‖a' m₁‖ ^ 2) * Real.sqrt (∑ n₁ ∈ oddSqf N', ‖b' n₁‖ ^ 2) ≤
              C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) *
              Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ) := by gcongr
          linarith [h1, show C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) *
              Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ) =
              C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
                ((Real.sqrt (M' : ℝ) + Real.sqrt (N' : ℝ)) * Real.sqrt (M' : ℝ) * Real.sqrt (N' : ℝ)) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_sqrt (by positivity)
  -- Sum over d₁, d₂, r, s
  have hdiv_r : ∀ r ∈ oddPos (Nat.sqrt M), (r.divisors.card : ℝ) ≤ C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by
    intro r hr
    have hrm : 1 ≤ r ∧ r ≤ Nat.sqrt M := by
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hr; exact hr.1
    refine (hdiv r hrm.1).trans (mul_le_mul_of_nonneg_left ?_ hC_div_pos.le)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (hrm.2.trans (Nat.sqrt_le_self M)).trans (Nat.le_mul_of_pos_right M hN)) (by positivity)
  have hdiv_s : ∀ s ∈ oddPos (Nat.sqrt N), (s.divisors.card : ℝ) ≤ C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by
    intro s hs
    have hsm : 1 ≤ s ∧ s ≤ Nat.sqrt N := by
      simp only [oddPos, Finset.mem_filter, Finset.mem_Icc] at hs; exact hs.1
    refine (hdiv s hsm.1).trans (mul_le_mul_of_nonneg_left ?_ hC_div_pos.le)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (hsm.2.trans (Nat.sqrt_le_self N)).trans (Nat.le_mul_of_pos_left N hM)) (by positivity)
  have hlog_M : (Nat.log 2 (Nat.sqrt M) + 1 : ℝ) ≤ C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by
    have h1 : Nat.sqrt M ≤ M * N := (Nat.sqrt_le_self M).trans (Nat.le_mul_of_pos_right M hN)
    calc (Nat.log 2 (Nat.sqrt M) + 1 : ℝ) ≤ (Nat.log 2 (M * N) + 1 : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
      _ ≤ C_log * (((M * N : ℕ) : ℝ) ^ (ε / 4)) := hlog (M * N) (Nat.mul_pos hM hN)
      _ = C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by push_cast; rfl
  have hlog_N : (Nat.log 2 (Nat.sqrt N) + 1 : ℝ) ≤ C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by
    have h1 : Nat.sqrt N ≤ M * N := (Nat.sqrt_le_self N).trans (Nat.le_mul_of_pos_left N hM)
    calc (Nat.log 2 (Nat.sqrt N) + 1 : ℝ) ≤ (Nat.log 2 (M * N) + 1 : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
      _ ≤ C_log * (((M * N : ℕ) : ℝ) ^ (ε / 4)) := hlog (M * N) (Nat.mul_pos hM hN)
      _ = C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) := by push_cast; rfl
  have hsqrtM_ge1 : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa using hM)
  have hsqrtN_ge1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa using hN)
  have hpow4 : (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
      (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) = ((M : ℝ) * (N : ℝ)) ^ ε := by
    rw [← Real.rpow_add hMN_pos, ← Real.rpow_add hMN_pos, ← Real.rpow_add hMN_pos]
    congr 1; ring
  rw [hsplit_rs]
  set P3 := C₀ * C_div ^ 2 * (((M : ℝ) * (N : ℝ)) ^ (ε / 4) * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
    (((M : ℝ) * (N : ℝ)) ^ (ε / 4)))
  calc ‖∑ r ∈ oddPos (Nat.sqrt M), ∑ s ∈ oddPos (Nat.sqrt N), _‖
      ≤ ∑ r ∈ oddPos (Nat.sqrt M), ∑ s ∈ oddPos (Nat.sqrt N),
          P3 * ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
            Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s hs => ?_))))
        split_ifs
        · refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun d₁ _ => norm_sum_le _ _))).trans ?_
          refine (Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ =>
            hblock_bd r hr s hs d₁ hd₁ d₂ hd₂))).trans ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard_mul := mul_le_mul (hdiv_s s hs) (hdiv_r r hr) (by positivity) (by positivity)
          calc (s.divisors.card : ℝ) * ((r.divisors.card : ℝ) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
                  ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
                    Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2))))
              = ((s.divisors.card : ℝ) * (r.divisors.card : ℝ)) * (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
                  ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
                    Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2))) := by ring
            _ ≤ ((C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 4))) * (C_div * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)))) *
                  (C₀ * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
                  ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
                    Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_right hcard_mul (by positivity)
            _ = P3 * ((M : ℝ) * Real.sqrt (N : ℝ) / ((r : ℝ) ^ 2 * (s : ℝ)) +
                  Real.sqrt (M : ℝ) * (N : ℝ) / ((r : ℝ) * (s : ℝ) ^ 2)) := by dsimp only [P3]; ring
        · rw [norm_zero]; positivity
    _ = P3 * (M : ℝ) * Real.sqrt (N : ℝ) *
          (∑ r ∈ oddPos (Nat.sqrt M), (1 : ℝ) / (r : ℝ) ^ 2) *
          (∑ s ∈ oddPos (Nat.sqrt N), (1 : ℝ) / (s : ℝ)) +
        P3 * Real.sqrt (M : ℝ) * (N : ℝ) *
          (∑ r ∈ oddPos (Nat.sqrt M), (1 : ℝ) / (r : ℝ)) *
          (∑ s ∈ oddPos (Nat.sqrt N), (1 : ℝ) / (s : ℝ) ^ 2) := by
        have hsum_prod : ∀ (f g : ℕ → ℝ),
            (∑ r ∈ oddPos (Nat.sqrt M), f r) * (∑ s ∈ oddPos (Nat.sqrt N), g s) =
            ∑ r ∈ oddPos (Nat.sqrt M), ∑ s ∈ oddPos (Nat.sqrt N), f r * g s := fun f g => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        rw [mul_assoc (P3 * (M : ℝ) * Real.sqrt (N : ℝ)), hsum_prod,
            mul_assoc (P3 * Real.sqrt (M : ℝ) * (N : ℝ)), hsum_prod,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun s _ => by ring)
    _ ≤ P3 * (M : ℝ) * Real.sqrt (N : ℝ) * 2 * (C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4))) +
        P3 * Real.sqrt (M : ℝ) * (N : ℝ) * (C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4))) * 2 := by
        have ht1 : (∑ r ∈ oddPos (Nat.sqrt M), (1 : ℝ) / (r : ℝ) ^ 2) ≤ 2 := sum_oddPos_inv_sq_le_two _
        have ht2 : (∑ s ∈ oddPos (Nat.sqrt N), (1 : ℝ) / (s : ℝ)) ≤ C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) :=
          (sum_oddPos_inv_le_log hsqrtN_ge1).trans hlog_N
        have ht3 : (∑ r ∈ oddPos (Nat.sqrt M), (1 : ℝ) / (r : ℝ)) ≤ C_log * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) :=
          (sum_oddPos_inv_le_log hsqrtM_ge1).trans hlog_M
        have ht4 : (∑ s ∈ oddPos (Nat.sqrt N), (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 := sum_oddPos_inv_sq_le_two _
        gcongr
    _ = (2 * C₀ * C_div ^ 2 * C_log) *
          ((((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) *
            (((M : ℝ) * (N : ℝ)) ^ (ε / 4)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 4))) *
          ((M : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (M : ℝ) * (N : ℝ)) := by dsimp only [P3]; ring
    _ = _ := by rw [hpow4]

/-! ## Section 3: Dyadic & middle-range Gaussian bilinear bounds for FI 1998 -/

/-- **Dyadic Heath-Brown Quadratic Large Sieve**:
for `d ∈ oddSqfDyad D` (`D ≤ d ≤ 2 D`) and `m ∈ oddSqf M`, gives the sharp `(√D + √M)` bound. -/
theorem heath_brown_dyadic_bilinear {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ D M : ℕ, 1 ≤ D → 1 ≤ M → ∀ α β : ℕ → ℂ,
      ‖∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, α d * β m * (jacobiSym (m : ℤ) d : ℂ)‖ ≤
        C * (((D : ℝ) * (M : ℝ)) ^ ε) * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) *
          Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hHB⟩ := heath_brown_quad_large_sieve_bilinear hε
  refine ⟨C₀ * (2 : ℝ) ^ (ε + 1), by positivity, fun D M hD hM α β => ?_⟩
  let α' : ℕ → ℂ := fun d => if d ∈ oddSqfDyad D then α d else 0
  have hsub : oddSqfDyad D ⊆ oddSqf (2 * D) := Finset.filter_subset _ _
  have heq : (∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, α d * β m * (jacobiSym (m : ℤ) d : ℂ)) =
      ∑ m ∈ oddSqf M, ∑ d ∈ oddSqf (2 * D), β m * α' d * (jacobiSym (m : ℤ) d : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    symm
    rw [← Finset.sum_subset hsub (fun d _ hnot => by simp [α', hnot])]
    refine Finset.sum_congr rfl (fun d hd => by simp only [α', if_pos hd]; ring)
  have hnorm_a' : (∑ d ∈ oddSqf (2 * D), ‖α' d‖ ^ 2) = ∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2 := by
    rw [← Finset.sum_subset hsub (fun d _ hnot => by simp [α', hnot])]
    exact Finset.sum_congr rfl (fun d hd => by simp only [α', if_pos hd])
  rw [heq]
  have hhb := hHB M (2 * D) hM (by omega) β α'
  rw [hnorm_a'] at hhb
  refine hhb.trans ?_
  have h2_rpow : ((M : ℝ) * ((2 * D : ℕ) : ℝ)) ^ ε = (2 : ℝ) ^ ε * (((D : ℝ) * (M : ℝ)) ^ ε) := by
    have h1 : (M : ℝ) * ((2 * D : ℕ) : ℝ) = 2 * ((D : ℝ) * (M : ℝ)) := by push_cast; ring
    rw [h1, Real.mul_rpow (by norm_num) (by positivity)]
  have hsqrt_2D : Real.sqrt ((2 * D : ℕ) : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
    have h1 : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
    rw [h1, Real.sqrt_mul (by norm_num)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  have h2pow : (2 : ℝ) ^ ε * 2 = (2 : ℝ) ^ (ε + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h2_rpow]
  have hsum_le : Real.sqrt (M : ℝ) + Real.sqrt ((2 * D : ℕ) : ℝ) ≤ 2 * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) := by
    linarith [Real.sqrt_nonneg (M : ℝ), hsqrt_2D]
  have h1 : C₀ * ((2 : ℝ) ^ ε * ((D : ℝ) * (M : ℝ)) ^ ε) * (Real.sqrt (M : ℝ) + Real.sqrt ((2 * D : ℕ) : ℝ)) *
      Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) * Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) ≤
      C₀ * ((2 : ℝ) ^ ε * ((D : ℝ) * (M : ℝ)) ^ ε) * (2 * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ))) *
      Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) * Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) := by
    gcongr
  refine h1.trans_eq ?_
  rw [← h2pow]; ring

/-- **Gaussian-integer signed bilinear form on `oddSqfDyad D`**:
handles arbitrary signs of `z.re` via `jacobiSym (-m) d = (-1 / d) * (m / d)`. -/
theorem jacobi_bilinear_gaussian_oddSqfDyad {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ D M : ℕ, 1 ≤ D → 1 ≤ M →
      ∀ (Z : Finset GaussianInt),
        (∀ z ∈ Z, Odd z.re.natAbs ∧ Squarefree z.re.natAbs ∧ z.re.natAbs ≤ M) →
      ∀ (γ : ℕ → ℂ) (α : GaussianInt → ℂ),
        ‖∑ d ∈ oddSqfDyad D, ∑ z ∈ Z, γ d * α z * (jacobiSym z.re d : ℂ)‖ ≤
          C * (((D : ℝ) * (M : ℝ)) ^ ε) * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) *
            Real.sqrt (∑ d ∈ oddSqfDyad D, ‖γ d‖ ^ 2) *
            Real.sqrt (∑ m ∈ oddSqf M, (∑ z ∈ Z.filter (fun z => z.re.natAbs = m), ‖α z‖) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hDy⟩ := heath_brown_dyadic_bilinear hε
  refine ⟨2 * C₀, by positivity, fun D M hD hM Z hZ γ α => ?_⟩
  let Zpos := Z.filter (fun z => 0 ≤ z.re)
  let Zneg := Z.filter (fun z => z.re < 0)
  have hpart : ∀ d : ℕ, (∑ z ∈ Z, γ d * α z * (jacobiSym z.re d : ℂ)) =
      (∑ z ∈ Zpos, γ d * α z * (jacobiSym z.re d : ℂ)) +
      (∑ z ∈ Zneg, γ d * α z * (jacobiSym z.re d : ℂ)) := fun d => by
    have hdisj : Disjoint Zpos Zneg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : Zpos ∪ Zneg = Z := by
      ext z; simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz; by_cases h0 : 0 ≤ z.re
        · exact Or.inl ⟨hz, h0⟩
        · exact Or.inr ⟨hz, by omega⟩
    rw [← hunion, Finset.sum_union hdisj]
  let β_pos (m : ℕ) : ℂ := ∑ z ∈ Zpos.filter (fun z => z.re.natAbs = m), α z
  let β_neg (m : ℕ) : ℂ := ∑ z ∈ Zneg.filter (fun z => z.re.natAbs = m), α z
  have hgroup_pos : (∑ d ∈ oddSqfDyad D, ∑ z ∈ Zpos, γ d * α z * (jacobiSym z.re d : ℂ)) =
      ∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, γ d * β_pos m * (jacobiSym (m : ℤ) d : ℂ) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hmaps : ∀ z ∈ Zpos, z.re.natAbs ∈ oddSqf M := fun z hz => by
      have hzZ := (Finset.mem_filter.mp hz).1
      rcases hZ z hzZ with ⟨hodd, hsqf, hle⟩
      have hge1 : 1 ≤ z.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hge1, hle⟩, hodd, hsqf⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    dsimp only [β_pos]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hz_pos : 0 ≤ z.re := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hm_eq : (m : ℤ) = z.re := by
      rw [← (Finset.mem_filter.mp hz).2]; exact Int.natAbs_of_nonneg hz_pos
    rw [hm_eq]
  have hgroup_neg : (∑ d ∈ oddSqfDyad D, ∑ z ∈ Zneg, γ d * α z * (jacobiSym z.re d : ℂ)) =
      ∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M,
        (γ d * (jacobiSym (-1) d : ℂ)) * β_neg m * (jacobiSym (m : ℤ) d : ℂ) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hmaps : ∀ z ∈ Zneg, z.re.natAbs ∈ oddSqf M := fun z hz => by
      have hzZ := (Finset.mem_filter.mp hz).1
      rcases hZ z hzZ with ⟨hodd, hsqf, hle⟩
      have hge1 : 1 ≤ z.re.natAbs := by rcases hodd with ⟨t, ht⟩; omega
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hge1, hle⟩, hodd, hsqf⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    dsimp only [β_neg]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hz_neg : z.re < 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hm_eq : z.re = (-1 : ℤ) * (m : ℤ) := by
      rw [← (Finset.mem_filter.mp hz).2]
      have := Int.ofNat_natAbs_of_nonpos hz_neg.le
      linarith
    rw [hm_eq, jacobiSym.mul_left]; push_cast; ring
  have hβ_pos_le : (∑ m ∈ oddSqf M, ‖β_pos m‖ ^ 2) ≤
      ∑ m ∈ oddSqf M, (∑ z ∈ Z.filter (fun z => z.re.natAbs = m), ‖α z‖) ^ 2 := by
    refine Finset.sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzp, hzm⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzp).1, hzm⟩
  have hβ_neg_le : (∑ m ∈ oddSqf M, ‖β_neg m‖ ^ 2) ≤
      ∑ m ∈ oddSqf M, (∑ z ∈ Z.filter (fun z => z.re.natAbs = m), ‖α z‖) ^ 2 := by
    refine Finset.sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzn, hzm⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzn).1, hzm⟩
  have hγ_neg_le : (∑ d ∈ oddSqfDyad D, ‖γ d * (jacobiSym (-1) d : ℂ)‖ ^ 2) ≤
      ∑ d ∈ oddSqfDyad D, ‖γ d‖ ^ 2 := by
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [norm_mul, mul_pow]
    have hj : ‖(jacobiSym (-1) d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy (-1) d with h | h | h <;> simp [h]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hj) (sq_nonneg _)).trans_eq (mul_one _)
  have h1 := hDy D M hD hM γ β_pos
  have h2 := hDy D M hD hM (fun d => γ d * (jacobiSym (-1) d : ℂ)) β_neg
  have hsum_split : (∑ d ∈ oddSqfDyad D, ∑ z ∈ Z, γ d * α z * (jacobiSym z.re d : ℂ)) =
      (∑ d ∈ oddSqfDyad D, ∑ z ∈ Zpos, γ d * α z * (jacobiSym z.re d : ℂ)) +
      (∑ d ∈ oddSqfDyad D, ∑ z ∈ Zneg, γ d * α z * (jacobiSym z.re d : ℂ)) := by
    simp_rw [hpart]; rw [Finset.sum_add_distrib]
  rw [hsum_split, hgroup_pos, hgroup_neg]
  refine (norm_add_le _ _).trans ?_
  have h1' : ‖∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, γ d * β_pos m * (jacobiSym (m : ℤ) d : ℂ)‖ ≤
      C₀ * (((D : ℝ) * (M : ℝ)) ^ ε) * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) *
        Real.sqrt (∑ d ∈ oddSqfDyad D, ‖γ d‖ ^ 2) *
        Real.sqrt (∑ m ∈ oddSqf M, (∑ z ∈ Z.filter (fun z => z.re.natAbs = m), ‖α z‖) ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβ_pos_le) (by positivity))
  have h2' : ‖∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, (γ d * (jacobiSym (-1) d : ℂ)) * β_neg m * (jacobiSym (m : ℤ) d : ℂ)‖ ≤
      C₀ * (((D : ℝ) * (M : ℝ)) ^ ε) * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) *
        Real.sqrt (∑ d ∈ oddSqfDyad D, ‖γ d‖ ^ 2) *
        Real.sqrt (∑ m ∈ oddSqf M, (∑ z ∈ Z.filter (fun z => z.re.natAbs = m), ‖α z‖) ^ 2) :=
    h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ_neg_le) (by positivity))
      (Real.sqrt_le_sqrt hβ_neg_le) (Real.sqrt_nonneg _) (by positivity))
  linarith

/-- **Middle-range bilinear cancellation for FI 1998 (`d ∈ [D, 2 D]` dividing `Im(star z₁ * z₂)`)**:
when `D ∈ [N^(1/3 - δ), N^(2/3 + δ)]` and `M ≥ N^(1/3 - δ)` (with `D, M ≤ N`),
any bilinear form `∑_{d ∈ oddSqfDyad D} ∑_{m ∈ oddSqf M} α d * β m * (m / d)` achieves explicit
power saving `N^(-(1/6) + δ/2 + ε)` over the trivial `√(D * M) * ‖α‖₂ * ‖β‖₂` bound. -/
theorem jacobi_bilinear_div_im_middle_range {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (D M : ℕ) (X δ : ℝ), 1 ≤ D → 1 ≤ M → 1 ≤ X → 0 ≤ δ →
      X ^ ((1 : ℝ) / 3 - δ) ≤ (D : ℝ) → (D : ℝ) ≤ X →
      X ^ ((1 : ℝ) / 3 - δ) ≤ (M : ℝ) → (M : ℝ) ≤ X →
      ∀ α β : ℕ → ℂ,
        ‖∑ d ∈ oddSqfDyad D, ∑ m ∈ oddSqf M, α d * β m * (jacobiSym (m : ℤ) d : ℂ)‖ ≤
          C * (X ^ (-(1 : ℝ) / 6 + δ / 2 + ε)) * Real.sqrt ((D : ℝ) * (M : ℝ)) *
            Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hDy⟩ := heath_brown_dyadic_bilinear (ε := ε / 2) (by positivity)
  refine ⟨2 * C₀, by positivity, fun D M X δ hD hM hX hδ hD_lo hD_hi hM_lo hM_hi α β => ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hX_pos : (0 : ℝ) < X := by linarith
  have hhb := hDy D M hD hM α β
  refine hhb.trans ?_
  have hrpow_DM : ((D : ℝ) * (M : ℝ)) ^ (ε / 2) ≤ X ^ ε := by
    have h1 : (D : ℝ) * (M : ℝ) ≤ X ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [mul_le_mul hD_hi hM_hi hM_pos.le hX_pos.le]
    calc ((D : ℝ) * (M : ℝ)) ^ (ε / 2) ≤ (X ^ (2 : ℝ)) ^ (ε / 2) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = X ^ ε := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hsave_D : (1 : ℝ) / Real.sqrt (D : ℝ) ≤ X ^ (-(1 : ℝ) / 6 + δ / 2) := by
    have h1 : X ^ (((1 : ℝ) / 3 - δ) / 2) ≤ Real.sqrt (D : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc X ^ (((1 : ℝ) / 3 - δ) / 2) = (X ^ ((1 : ℝ) / 3 - δ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ (D : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hD_lo (by norm_num)
    calc (1 : ℝ) / Real.sqrt (D : ℝ) ≤ 1 / X ^ (((1 : ℝ) / 3 - δ) / 2) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = X ^ (-(((1 : ℝ) / 3 - δ) / 2)) := by rw [one_div, ← Real.rpow_neg hX_pos.le]
      _ = X ^ (-(1 : ℝ) / 6 + δ / 2) := by congr 1; ring
  have hsave_M : (1 : ℝ) / Real.sqrt (M : ℝ) ≤ X ^ (-(1 : ℝ) / 6 + δ / 2) := by
    have h1 : X ^ (((1 : ℝ) / 3 - δ) / 2) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc X ^ (((1 : ℝ) / 3 - δ) / 2) = (X ^ ((1 : ℝ) / 3 - δ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hM_lo (by norm_num)
    calc (1 : ℝ) / Real.sqrt (M : ℝ) ≤ 1 / X ^ (((1 : ℝ) / 3 - δ) / 2) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = X ^ (-(((1 : ℝ) / 3 - δ) / 2)) := by rw [one_div, ← Real.rpow_neg hX_pos.le]
      _ = X ^ (-(1 : ℝ) / 6 + δ / 2) := by congr 1; ring
  have hsum_sqrt : Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ) ≤
      2 * X ^ (-(1 : ℝ) / 6 + δ / 2) * Real.sqrt ((D : ℝ) * (M : ℝ)) := by
    have heq : Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ) =
        ((1 : ℝ) / Real.sqrt (M : ℝ) + (1 : ℝ) / Real.sqrt (D : ℝ)) * Real.sqrt ((D : ℝ) * (M : ℝ)) := by
      rw [Real.sqrt_mul hD_pos.le]
      have hD_s : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      have hM_s : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hD_s, hM_s]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hX_comb : X ^ ε * X ^ (-(1 : ℝ) / 6 + δ / 2) = X ^ (-(1 : ℝ) / 6 + δ / 2 + ε) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hnorm_a_nn : 0 ≤ Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) := Real.sqrt_nonneg _
  have hnorm_b_nn : 0 ≤ Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) := Real.sqrt_nonneg _
  calc C₀ * (((D : ℝ) * (M : ℝ)) ^ (ε / 2)) * (Real.sqrt (D : ℝ) + Real.sqrt (M : ℝ)) *
        Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2)
      ≤ C₀ * (X ^ ε) * (2 * X ^ (-(1 : ℝ) / 6 + δ / 2) * Real.sqrt ((D : ℝ) * (M : ℝ))) *
        Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) := by gcongr
    _ = (2 * C₀) * (X ^ ε * X ^ (-(1 : ℝ) / 6 + δ / 2)) * Real.sqrt ((D : ℝ) * (M : ℝ)) *
        Real.sqrt (∑ d ∈ oddSqfDyad D, ‖α d‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖β m‖ ^ 2) := by ring
    _ = _ := by rw [hX_comb]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
