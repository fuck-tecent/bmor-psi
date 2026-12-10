import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux2

/-!
Helpers for the MAIN TERM family, part 3: Euler products for the Dirichlet series of the
singular-series coefficients (towards `Dq_dirichlet_series`, paper (2.11)).
-/

namespace GouB2

open Filter

/-! ### A generic Euler product -/

/-- `m ↦ (∏_{p ∣ m} c p) m^(-z)`. -/
noncomputable def mtEf (c : ℕ → ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ((∏ p ∈ m.primeFactors, c p : ℝ) : ℂ) * (m : ℂ) ^ (-z)

theorem mt_natpow_cpow (p e : ℕ) (w : ℂ) : (((p ^ e : ℕ)) : ℂ) ^ w = ((p : ℂ) ^ w) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem mt_zero_cpow_neg {z : ℂ} (hz : 1 < z.re) : ((0 : ℕ) : ℂ) ^ (-z) = 0 := by
  rw [Nat.cast_zero, Complex.zero_cpow]
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem mt_norm_x_lt {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 1 < z.re) : ‖(p : ℂ) ^ (-z)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
  simp
  linarith

theorem mt_euler (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p) (hc : ∀ p, c p ≤ 2) {z : ℂ} (hz : 1 < z.re) :
    Summable (fun m => ‖mtEf c z m‖) ∧
    HasProd (fun p : ℕ => if p.Prime then
        (1 - ((c p : ℝ) : ℂ)) + ((c p : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-z))⁻¹ else 1)
      (∑' m, mtEf c z m) := by
  have hf0 : mtEf c z 0 = 0 := by
    unfold mtEf
    rw [mt_zero_cpow_neg hz, mul_zero]
  have hf1 : mtEf c z 1 = 1 := by simp [mtEf]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → mtEf c z (m * n) = mtEf c z m * mtEf c z n := by
    intro m n hmn
    unfold mtEf
    rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    push_cast
    ring
  have hsum : Summable (fun m => ‖mtEf c z m‖) := by
    obtain ⟨C, hC, hCb⟩ := pow_card_primeFactors_le 2 (by norm_num) ((z.re - 1) / 2) (by linarith)
    have hb : ∀ m : ℕ, ‖mtEf c z m‖ ≤ C * (m : ℝ) ^ ((z.re - 1) / 2 - z.re) := by
      intro m
      rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst h0
        rw [hf0, norm_zero]
        exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · unfold mtEf
        rw [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos hm]
        have hp0 : 0 ≤ ∏ p ∈ m.primeFactors, c p := Finset.prod_nonneg (fun p _ => hc0 p)
        rw [Real.norm_of_nonneg hp0]
        have hprod : ∏ p ∈ m.primeFactors, c p ≤ 2 ^ m.primeFactors.card := by
          calc ∏ p ∈ m.primeFactors, c p ≤ ∏ p ∈ m.primeFactors, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun p _ => hc0 p) (fun p _ => hc p)
            _ = 2 ^ m.primeFactors.card := by rw [Finset.prod_const]
        have h2 := hCb m hm
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hre : (-z).re = -z.re := by simp
        rw [hre]
        calc (∏ p ∈ m.primeFactors, c p) * (m : ℝ) ^ (-z.re)
            ≤ (C * (m : ℝ) ^ ((z.re - 1) / 2)) * (m : ℝ) ^ (-z.re) :=
              mul_le_mul_of_nonneg_right (hprod.trans h2) (Real.rpow_nonneg hmpos.le _)
          _ = C * (m : ℝ) ^ ((z.re - 1) / 2 - z.re) := by
              rw [mul_assoc, ← Real.rpow_add hmpos]
              ring_nf
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C)
  refine ⟨hsum, ?_⟩
  have h := EulerProduct.eulerProduct_hasProd_mulIndicator hf1 hmul hsum hf0
  convert h using 1
  funext p
  by_cases hp : p.Prime
  · rw [if_pos hp, Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hp)]
    symm
    apply HasSum.tsum_eq
    have hx := mt_norm_x_lt hp hz
    have hterm : (fun e => mtEf c z (p ^ e)) = fun e =>
        ((c p : ℝ) : ℂ) * ((p : ℂ) ^ (-z)) ^ e + (if e = 0 then 1 - ((c p : ℝ) : ℂ) else 0) := by
      funext e
      unfold mtEf
      rcases Nat.eq_zero_or_pos e with h0 | he
      · subst h0
        simp
      · rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton, mt_natpow_cpow,
          if_neg he.ne', add_zero]
    rw [hterm]
    have h2 : HasSum (fun e : ℕ => if e = 0 then 1 - ((c p : ℝ) : ℂ) else 0)
        (1 - ((c p : ℝ) : ℂ)) := hasSum_ite_eq 0 _
    have h3 := ((hasSum_geometric_of_norm_lt_one hx).mul_left ((c p : ℝ) : ℂ)).add h2
    convert h3 using 1
    ring
  · rw [if_neg hp, Set.mulIndicator_of_notMem (show p ∉ {p | Nat.Prime p} from hp)]

/-- The Euler product of `ζ`, indexed by all naturals. -/
theorem mt_zeta_hasProd {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p : ℕ => if p.Prime then (1 - (p : ℂ) ^ (-z))⁻¹ else 1) (riemannZeta z) := by
  obtain ⟨_, h⟩ := mt_euler (fun _ => 1) (fun _ => zero_le_one) (fun _ => by norm_num) hz
  have e1 : (fun p : ℕ => if p.Prime then (1 - (((fun _ => (1 : ℝ)) p : ℝ) : ℂ)) +
      (((fun _ => (1 : ℝ)) p : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-z))⁻¹ else 1) =
      fun p : ℕ => if p.Prime then (1 - (p : ℂ) ^ (-z))⁻¹ else 1 := by
    funext p
    simp
  have e2 : ∑' m, mtEf (fun _ => 1) z m = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_cpow hz]
    congr 1
    funext m
    simp [mtEf, Complex.cpow_neg]
  rw [e1, e2] at h
  exact h

/-! ### The Euler product `Gq` for `Re z ≥ 1` -/

theorem mt_norm_Fp_sub_one_le (p : ℕ) (hp : p.Prime) (z : ℂ) (h1 : 1 ≤ z.re) :
    ‖Fp p z - 1‖ ≤ 8 * (p : ℝ) ^ (-2 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Fp_sub_one p hp z, norm_div, norm_pow]
  have hA : ‖(p : ℂ) ^ (-1 - z)‖ ≤ (p : ℝ) ^ (-2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    simp
    linarith
  have hB : ‖1 / (p : ℂ) ^ 2‖ = (p : ℝ) ^ (-2 : ℝ) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, Real.rpow_neg hp0.le,
      Real.rpow_two, one_div]
  have hnum : ‖(p : ℂ) ^ (-1 - z) - 1 / (p : ℂ) ^ 2‖ ≤ 2 * (p : ℝ) ^ (-2 : ℝ) := by
    calc _ ≤ ‖(p : ℂ) ^ (-1 - z)‖ + ‖1 / (p : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ (p : ℝ) ^ (-2 : ℝ) + (p : ℝ) ^ (-2 : ℝ) := by rw [hB]; linarith
      _ = _ := by ring
  have hden : (1 / 4 : ℝ) ≤ ‖1 - 1 / (p : ℂ)‖ ^ 2 := by
    have := half_le_norm_one_sub_inv p hp
    nlinarith
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-2 : ℝ) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem mt_Gq_hasProd (q : ℕ) {z : ℂ} (hz : 1 ≤ z.re) :
    HasProd (fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ q then Fp p z else 1) (Gq q z) := by
  have hb : ∀ n : ℕ, ‖gqTerm q z n‖ ≤ 8 * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    unfold gqTerm
    split_ifs with h
    · exact mt_norm_Fp_sub_one_le n h.1 z hz
    · rw [norm_zero]; positivity
  have hs : Summable (fun n => ‖gqTerm q z n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 8)
  have hm := multipliable_one_add_of_summable hs
  have e : (fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ q then Fp p z else 1) =
      fun n => 1 + gqTerm q z n := by
    funext n
    unfold gqTerm
    split_ifs <;> ring
  rw [e, Gq_eq_tprod]
  exact hm.hasProd

end GouB2
