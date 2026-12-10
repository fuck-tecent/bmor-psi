import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux3

/-!
Helpers for the MAIN TERM family, part 4: the Dirichlet series of the infinite product `T_q(m)`
appearing in `Kq` equals `ζ(z) Gq(z)`, first for even `q`.
-/

namespace GouB2

open Filter

/-- The local factor of the infinite product in `Kq`. -/
noncomputable def mtTfam (q m p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ q then
    (if p ∣ m then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)
  else 1

/-- The infinite product in `Kq`. -/
noncomputable def mtT (q m : ℕ) : ℝ := ∏' p : ℕ, mtTfam q m p

noncomputable def mtAfam (q p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ q then (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def mtA (q : ℕ) : ℝ := ∏' p : ℕ, mtAfam q p

noncomputable def mtc (q p : ℕ) : ℝ := if p ∣ q then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem mt_Kq_eq (q h : ℕ) : Kq q h = (q : ℝ) / (Nat.totient q : ℝ) ^ 2 *
    (∑ d ∈ (q.gcd h).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) * mtT q h :=
  rfl

theorem mt_Afam_hasProd (q : ℕ) : HasProd (mtAfam q) (mtA q) := by
  let u : ℕ → ℝ := fun p => if Nat.Prime p ∧ ¬ p ∣ q then -1 / ((p : ℝ) - 1) ^ 2 else 0
  have hb : ∀ n : ℕ, ‖u n‖ ≤ 4 * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    simp only [u]
    split_ifs with h
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h.1.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have h2 : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      rw [Real.rpow_neg hn0.le, Real.rpow_two, norm_div, norm_neg, norm_one,
        Real.norm_of_nonneg (by positivity), div_le_iff₀ (by nlinarith)]
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [norm_zero]; positivity
  have hs : Summable (fun n => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4)
  have hm := multipliable_one_add_of_summable hs
  have e : mtAfam q = fun n => 1 + u n := by
    funext n
    simp only [mtAfam, u]
    split_ifs with h
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h.1.two_le
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    · ring
  unfold mtA
  rw [e]
  exact hm.hasProd

/-- For even `q` and `m ≠ 0`, `T_q(m) = A_q ∏_{p ∣ m} c_q(p)`. -/
theorem mt_T_even (q : ℕ) (he : 2 ∣ q) (m : ℕ) (hm : m ≠ 0) :
    HasProd (mtTfam q m) (mtA q * ∏ p ∈ m.primeFactors, mtc q p) := by
  have hβ : HasProd (fun p => if p ∈ m.primeFactors then mtc q p else 1)
      (∏ p ∈ m.primeFactors, mtc q p) := by
    have h : HasProd (fun p => if p ∈ m.primeFactors then mtc q p else 1)
        (∏ b ∈ m.primeFactors, (fun p => if p ∈ m.primeFactors then mtc q p else 1) b) :=
      hasProd_prod_of_ne_finset_one (fun b hb => by simp only [hb, if_false])
    rwa [Finset.prod_congr rfl (fun p hp => if_pos hp)] at h
  have h := (mt_Afam_hasProd q).mul hβ
  convert h using 1
  funext p
  simp only [mtTfam, mtAfam, mtc]
  by_cases hp : Nat.Prime p ∧ ¬ p ∣ q
  · rw [if_pos hp, if_pos hp]
    have hp2 : p ≠ 2 := by
      intro h2
      exact hp.2 (h2 ▸ he)
    have hpge : (3 : ℝ) ≤ p := by
      have := hp.1.two_le
      have h3 : 3 ≤ p := by omega
      exact_mod_cast h3
    have hn1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (p : ℝ) - 2 ≠ 0 := by linarith
    by_cases hpm : p ∣ m
    · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hpm, hm⟩
      rw [if_pos hpm, if_pos hmem, if_neg hp.2]
      field_simp
    · have hmem : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
      rw [if_neg hpm, if_neg hmem, mul_one]
  · rw [if_neg hp, if_neg hp, one_mul]
    split_ifs with h1 h2 <;> first | rfl |
      (exfalso; exact hp ⟨Nat.prime_of_mem_primeFactors h1, h2⟩)

theorem mt_c_bounds (q : ℕ) (hq : 0 < q) (he : 2 ∣ q) (p : ℕ) : 0 ≤ mtc q p ∧ mtc q p ≤ 2 := by
  unfold mtc
  split_ifs with h
  · norm_num
  · have hp1 : p ≠ 1 := by rintro rfl; exact h (one_dvd q)
    have hp2 : p ≠ 2 := by rintro rfl; exact h he
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      norm_num
    · have h3 : 3 ≤ p := by omega
      have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
      constructor
      · apply div_nonneg <;> linarith
      · rw [div_le_iff₀ (by linarith)]
        linarith

/-- Even `q`: `Σ_m T_q(m) m^(-z) = ζ(z) Gq(z)`, absolutely, for `Re z > 1`. -/
theorem mt_T_series_even (q : ℕ) (hq : 0 < q) (he : 2 ∣ q) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun m : ℕ => ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) (riemannZeta z * Gq q z) ∧
      Summable (fun m : ℕ => ‖((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)‖) := by
  obtain ⟨hS, hL⟩ := mt_euler (mtc q) (fun p => (mt_c_bounds q hq he p).1)
    (fun p => (mt_c_bounds q hq he p).2) hz
  have hterm : (fun m : ℕ => ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) =
      fun m => ((mtA q : ℝ) : ℂ) * mtEf (mtc q) z m := by
    funext m
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      unfold mtEf
      rw [mt_zero_cpow_neg hz]
      ring
    · have h := (mt_T_even q he m hm.ne').tprod_eq
      unfold mtT
      rw [h]
      unfold mtEf
      push_cast
      ring
  have hα : HasProd (fun p => ((mtAfam q p : ℝ) : ℂ)) ((mtA q : ℝ) : ℂ) :=
    (mt_Afam_hasProd q).map Complex.ofRealHom Complex.continuous_ofReal
  have hG := mt_Gq_hasProd q (z := z) hz.le
  have hζ := mt_zeta_hasProd hz
  have hfam : (fun p : ℕ => (if p.Prime then (1 - (p : ℂ) ^ (-z))⁻¹ else 1) *
      (if Nat.Prime p ∧ ¬ p ∣ q then Fp p z else 1)) =
      fun p : ℕ => ((mtAfam q p : ℝ) : ℂ) * (if p.Prime then
        (1 - ((mtc q p : ℝ) : ℂ)) + ((mtc q p : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-z))⁻¹ else 1) := by
    funext p
    by_cases hp : p.Prime
    · have hx := mt_norm_x_lt hp hz
      have hx1 : (1 : ℂ) - (p : ℂ) ^ (-z) ≠ 0 := by
        intro h0
        have : (p : ℂ) ^ (-z) = 1 := by linear_combination -h0
        rw [this, norm_one] at hx
        exact lt_irrefl _ hx
      simp only [if_pos hp, mtAfam, mtc]
      by_cases hpq : p ∣ q
      · simp [hpq]
      · have hc : Nat.Prime p ∧ ¬ p ∣ q := ⟨hp, hpq⟩
        rw [if_pos hc, if_pos hc, if_neg hpq]
        have hp2 : p ≠ 2 := by
          intro h2
          exact hpq (h2 ▸ he)
        have h3 : 3 ≤ p := by have := hp.two_le; omega
        have hpge : (3 : ℝ) ≤ p := by exact_mod_cast h3
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hn1 : (p : ℂ) - 1 ≠ 0 := by
          intro h0
          have : ((p : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination h0
          have := Complex.ofReal_injective this
          linarith
        have hn2 : (p : ℂ) - 2 ≠ 0 := by
          intro h0
          have : ((p : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; linear_combination h0
          have := Complex.ofReal_injective this
          linarith
        have hcp : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
          rw [show -1 - z = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ hp0,
            Complex.cpow_neg_one]
        unfold Fp
        rw [hcp]
        push_cast
        field_simp
        ring
    · simp [hp, mtAfam]
  have h1 := hζ.mul hG
  rw [hfam] at h1
  have hval := h1.unique (hα.mul hL)
  refine ⟨?_, ?_⟩
  · rw [hterm, hval]
    exact (hS.of_norm.hasSum).mul_left _
  · refine (hS.mul_left ‖((mtA q : ℝ) : ℂ)‖).congr (fun m => ?_)
    rw [congrFun hterm m, norm_mul]

end GouB2
