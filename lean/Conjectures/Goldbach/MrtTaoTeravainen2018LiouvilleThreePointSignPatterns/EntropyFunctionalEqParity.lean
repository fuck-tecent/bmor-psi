import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqReindex

/-!
# One-Step and Two-Step Parity-Flip Estimates for Tao-Teravainen (2018)

Pure-Mathlib helper module (importing EntropyFunctionalEqReindex, no Main) containing:
- Elementary growth lemmas and finite common threshold extraction,
- `comp1_one_step`: 1-step comparison `avgW W m₁ m₂ x ≈ -(S_out / U) * fLog3 x 1`,
- `comp2_two_step`: 2-step parity flip `2 * |avgW W m₁ m₂ x| ≤ small` via Turan-Kubilius.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section
lemma disjoint_dyadicPrimes {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (dyadicPrimes m₁) (dyadicPrimes m₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have ⟨a1, b1, _⟩ := mem_dyadicPrimes.mp h1
  have ⟨a2, b2, _⟩ := mem_dyadicPrimes.mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ### Section 3: Computation 1 (1-step comparison) and Computation 2 (2-step parity flip) -/

/-- Double-log average of `fLog3 x` over integers in `(2^m₁, 2^m₂]` coprime to `W`. -/
def avgW (W m₁ m₂ : ℕ) (x : ℝ) : ℝ :=
  (1 / UWeight (2 ^ m₁) (2 ^ m₂)) *
    ∑ a ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W),
      ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a

/-- Computation 1: 1-step comparison gives `avgW W m₁ m₂ x ≈ -(S_out / U) * fLog3 x 1`. -/
lemma comp1_one_step {w m₁ m₂ : ℕ} (hw : 2 ≤ w) (hm₁ : 2 ≤ m₁) (hm12 : m₁ < m₂)
    {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : Real.exp 2 ≤ x)
    (hT16 : 16 ≤ harmIco m₁ m₂)
    (hpart : ∀ k ∈ Finset.Icc (2 ^ m₁) (2 ^ m₂),
      |∑ a ∈ Finset.Icc 1 k,
        (ArithmeticFunction.vonMangoldt a -
          (if Nat.Coprime a (primorialW w) then
            (primorialW w : ℝ) / (Nat.totient (primorialW w) : ℝ) else 0)) * fLog3 x a| ≤
        2 * δ * (k : ℝ))
    (hnp : ∀ m ∈ Finset.Ico m₁ m₂,
      2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) / ((2 ^ m : ℕ) : ℝ) ≤ δ / (m : ℝ))
    (hafe1 : ∑ m ∈ Finset.Ico m₁ m₂,
      ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ 1),
        (1 / (p : ℝ)) * |fLog3 x 1 + fLog3 x (1 * p)| ≤
      6 * Real.sqrt (harmIco m₁ m₂) + δ) :
    let W := primorialW w
    let U := UWeight (2 ^ m₁) (2 ^ m₂)
    let Sout := ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 : ℝ) / (p : ℝ)
    |avgW W m₁ m₂ x + (Sout / U) * fLog3 x 1| ≤
      14 * δ + 24 / Real.sqrt (harmIco m₁ m₂) := by
  intro W U Sout
  have hx3 : 3 ≤ x := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogx2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx
  have hf2 : ∀ a : ℕ, |fLog3 x a| ≤ 2 := fun a => by
    have h1 := abs_fLog3_le hx3 a
    have h2 : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hU_lo : (1 / 4 : ℝ) * harmIco m₁ m₂ ≤ U := (UWeight_bounds hm₁ hm12.le).1
  have hU_ge4 : 4 ≤ U := by linarith
  have hU_pos : 0 < U := by linarith
  have hMlt : 2 ^ m₁ < 2 ^ m₂ := Nat.pow_lt_pow_right (by norm_num) hm12
  have hM1_ge4 : 4 ≤ 2 ^ m₁ := by
    have : 2 ^ 2 ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hm₁
    omega
  -- Step 1: Abel summation from cumulative comparison to double-log weighted difference
  let g : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a * fLog3 x a
  let h : ℕ → ℝ := fun a =>
    (if Nat.Coprime a W then (W : ℝ) / (Nat.totient W : ℝ) else 0) * fLog3 x a
  have habel := abel_summation_Ioc hMlt g h uWeight
    (fun k hk => uWeight_nonneg (by have := (Finset.mem_Ioc.mp hk).1; omega))
    (fun k hk1 _ => uWeight_anti (by omega) (by omega))
    (by positivity : 0 ≤ 2 * δ)
    (fun k hk => by
      have hk' := hpart k hk
      have heq : ∑ a ∈ Finset.Icc 1 k, (g a - h a) =
          ∑ a ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt a -
            (if Nat.Coprime a W then (W : ℝ) / (Nat.totient W : ℝ) else 0)) * fLog3 x a :=
        Finset.sum_congr rfl fun a _ => by dsimp [g, h]; ring
      rwa [heq])
  have huM2_le1 : uWeight (2 ^ m₂) ≤ 1 := by
    unfold uWeight
    have hge4 : 4 ≤ 2 ^ m₂ := by omega
    have hlog1 : 1 ≤ Real.log ((2 ^ m₂ : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((2 ^ m₂ : ℕ) : ℝ) := by
        have := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
        have h4 : (4 : ℝ) ≤ ((2 ^ m₂ : ℕ) : ℝ) := by exact_mod_cast hge4
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he
    have ha1 : (1 : ℝ) ≤ ((2 ^ m₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ m₂)
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have huM1_le2 : (2 * ((2 ^ m₁ : ℕ) : ℝ) + 1) * uWeight (2 ^ m₁ + 1) ≤ 2 := by
    unfold uWeight
    have hlog1 : 1 ≤ Real.log ((2 ^ m₁ + 1 : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((2 ^ m₁ + 1 : ℕ) : ℝ) := by
        have := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
        have h5 : (5 : ℝ) ≤ ((2 ^ m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 ^ m₁ + 1)
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he
    have hpos : (0 : ℝ) < ((2 ^ m₁ + 1 : ℕ) : ℝ) * Real.log ((2 ^ m₁ + 1 : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ hpos]
    push_cast at hlog1 ⊢
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m₁ := by positivity
    nlinarith
  have hdiff_h :
      ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), h a * uWeight a = U * avgW W m₁ m₂ x := by
    unfold avgW
    rw [← mul_assoc, mul_one_div_cancel hU_pos.ne', one_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by dsimp [h]; split_ifs <;> ring
  have hstep1 :
      |(1 / U) * (∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a) - avgW W m₁ m₂ x| ≤
        6 * δ := by
    have hrew : (1 / U) * (∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a) - avgW W m₁ m₂ x =
        (1 / U) * ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), (g a - h a) * uWeight a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hdiff_h]; field_simp [hU_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / U)]
    have hbrack : uWeight (2 ^ m₂) + (2 * ((2 ^ m₁ : ℕ) : ℝ) + 1) * uWeight (2 ^ m₁ + 1) + U ≤
        3 * U := by linarith
    have h1 := mul_le_mul_of_nonneg_left (habel.trans (mul_le_mul_of_nonneg_left hbrack (by positivity)))
      (by positivity : 0 ≤ 1 / U)
    have h2 : (1 / U) * (2 * δ * (3 * U)) = 6 * δ := by field_simp [hU_pos.ne']; ring
    linarith
  -- Step 2: Strip non-prime prime powers across dyadic bands
  have hstep2 :
      |(1 / U) * (∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a) -
        (1 / U) * ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p| ≤
        4 * δ := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / U),
      sum_Ioc_dyadic_split hm12.le, ← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ m ∈ Finset.Ico m₁ m₂,
          (∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), g a * uWeight a -
            ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p)| ≤ δ * harmIco m₁ m₂ := by
      calc
        |∑ m ∈ Finset.Ico m₁ m₂,
            (∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), g a * uWeight a -
              ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p)|
          ≤ ∑ m ∈ Finset.Ico m₁ m₂,
              |∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), g a * uWeight a -
                ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico m₁ m₂, (δ / (m : ℝ)) :=
            Finset.sum_le_sum fun m hmI =>
              (sum_vonMangoldt_nonprime_uWeight_dyadic (le_trans hm₁ (Finset.mem_Ico.mp hmI).1)
                (fLog3 x) hf2).trans (hnp m hmI)
        _ = δ * harmIco m₁ m₂ := by
            unfold harmIco; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
    calc
      (1 / U) * _ ≤ (1 / U) * (δ * harmIco m₁ m₂) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 4 * δ := by
        rw [one_div_mul_eq_div, div_le_iff₀ hU_pos]; nlinarith [hU_lo, hδ]
  -- Step 3: Approximate functional equation at `a = 1`
  have hstep3 :
      |(1 / U) * (∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p) +
        (Sout / U) * fLog3 x 1| ≤ 24 / Real.sqrt (harmIco m₁ m₂) + 4 * δ := by
    have hfilt1 : ∀ m ∈ Finset.Ico m₁ m₂,
        (dyadicPrimes m).filter (fun p => ¬ p ∣ 1) = dyadicPrimes m := by
      intro m _
      ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp hdiv; have hpr := (mem_dyadicPrimes.mp hp).2.2
      exact hpr.ne_one (Nat.dvd_one.mp hdiv)
    have hafe1' : ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m,
        (1 / (p : ℝ)) * |fLog3 x 1 + fLog3 x p| ≤ 6 * Real.sqrt (harmIco m₁ m₂) + δ := by
      refine le_trans ?_ hafe1
      exact le_of_eq (Finset.sum_congr rfl fun m hmI => by
        rw [hfilt1 m hmI]; refine Finset.sum_congr rfl fun p _ => by rw [one_mul])
    have hrew :
        (1 / U) * (∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p) +
          (Sout / U) * fLog3 x 1 =
        (1 / U) * ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m,
          (1 / (p : ℝ)) * (fLog3 x 1 + fLog3 x p) := by
      have h1 : (Sout / U) * fLog3 x 1 = (1 / U) * (Sout * fLog3 x 1) := by ring
      rw [h1, ← mul_add]
      congr 1
      dsimp [Sout]
      rw [Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / U)]
    have habs_le :
        |∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * (fLog3 x 1 + fLog3 x p)| ≤
          6 * Real.sqrt (harmIco m₁ m₂) + δ := by
      calc
        |∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * (fLog3 x 1 + fLog3 x p)|
          ≤ ∑ m ∈ Finset.Ico m₁ m₂, |∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * (fLog3 x 1 + fLog3 x p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * |fLog3 x 1 + fLog3 x p| := by
            refine Finset.sum_le_sum fun m _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ))]
        _ ≤ 6 * Real.sqrt (harmIco m₁ m₂) + δ := hafe1'
    have hTpos : 0 < harmIco m₁ m₂ := by linarith
    have hsTpos : 0 < Real.sqrt (harmIco m₁ m₂) := Real.sqrt_pos.mpr hTpos
    have hinvU : 1 / U ≤ 4 / harmIco m₁ m₂ := by
      rw [div_le_div_iff₀ hU_pos hTpos]; linarith
    calc
      (1 / U) * _ ≤ (4 / harmIco m₁ m₂) * (6 * Real.sqrt (harmIco m₁ m₂) + δ) :=
        mul_le_mul hinvU habs_le (abs_nonneg _) (by positivity)
      _ = 24 / Real.sqrt (harmIco m₁ m₂) + 4 * δ / harmIco m₁ m₂ := by
        have hsq : Real.sqrt (harmIco m₁ m₂) * Real.sqrt (harmIco m₁ m₂) = harmIco m₁ m₂ :=
          Real.mul_self_sqrt hTpos.le
        field_simp [hTpos.ne', hsTpos.ne']; nlinarith [hsq]
      _ ≤ 24 / Real.sqrt (harmIco m₁ m₂) + 4 * δ := by
        have h1 : 4 * δ / harmIco m₁ m₂ ≤ 4 * δ := by
          rw [div_le_iff₀ hTpos]; nlinarith
        linarith
  have ht1 := abs_sub_le (avgW W m₁ m₂ x)
    ((1 / U) * ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a)
    (-((Sout / U) * fLog3 x 1))
  have ht2 := abs_sub_le
    ((1 / U) * ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a)
    ((1 / U) * ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * fLog3 x p)
    (-((Sout / U) * fLog3 x 1))
  simp only [sub_neg_eq_add] at ht1 ht2
  rw [abs_sub_comm (avgW W m₁ m₂ x) ((1 / U) * ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), g a * uWeight a)] at ht1
  linarith

set_option maxHeartbeats 400000 in
/-- Computation 2: 2-step parity flip via elementary Turan-Kubilius + `approx_func_eq` gives
`2 * |avgW W m₁ m₂ x| ≤ small`. -/
lemma comp2_two_step {w mLo mHi m₁ m₂ : ℕ} (hw : 2 ≤ w) (hmLo : 2 ≤ mLo)
    (hmLH : mLo < mHi) (hmH1 : 2 * mHi + 2 ≤ m₁) (hm12 : m₁ < m₂)
    (hw_lt : w < 2 ^ mLo) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : Real.exp 2 ≤ x)
    (hU1 : 1 ≤ UWeight (2 ^ m₁) (2 ^ m₂))
    (hSQ1 : 1 ≤ ∑ p ∈ (Finset.Ico mLo mHi).biUnion dyadicPrimes, (1 : ℝ) / (p : ℝ))
    (hM_dvd : primorialW w * (primorialW w + 1) * 2 ^ mHi ≤ Nat.totient (primorialW w) * 2 ^ m₁)
    (hM_tk :
      5 * (primorialW w : ℝ) * ((primorialW w : ℝ) + 1) *
        ((((Finset.Ico mLo mHi).biUnion dyadicPrimes).card : ℝ) +
          ∑ p ∈ (Finset.Ico mLo mHi).biUnion dyadicPrimes, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      (Nat.totient (primorialW w) : ℝ) * ((2 ^ m₁ : ℕ) : ℝ) *
        (∑ p ∈ (Finset.Ico mLo mHi).biUnion dyadicPrimes, (1 : ℝ) / (p : ℝ)))
    (hafe_all : ∀ a' ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a' => Nat.Coprime a' (primorialW w)),
      ∑ m ∈ Finset.Ico mLo mHi,
        ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a'),
          (1 / (p : ℝ)) * |fLog3 x a' + fLog3 x (a' * p)| ≤
        6 * Real.sqrt (harmIco mLo mHi) + δ) :
    let W := primorialW w
    let Q := (Finset.Ico mLo mHi).biUnion dyadicPrimes
    let SQ := ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
    2 * |avgW W m₁ m₂ x| ≤
      32 / Real.sqrt SQ +
      14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) +
      16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) / SQ +
      128 / (SQ * ((2 ^ mLo : ℕ) : ℝ)) := by
  intro W Q SQ
  have hW2 : 2 ≤ W := primorialW_ge_two hw
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hSQ_pos : 0 < SQ := by linarith
  have hx3 : 3 ≤ x := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogx2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx
  have hf2 : ∀ a : ℕ, |fLog3 x a| ≤ 2 := fun a => by
    have h1 := abs_fLog3_le hx3 a
    have h2 : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hm₁_ge2 : 2 ≤ m₁ := by omega
  set U := UWeight (2 ^ m₁) (2 ^ m₂)
  have hU_lo : (1 / 4 : ℝ) * harmIco m₁ m₂ ≤ U := (UWeight_bounds hm₁_ge2 hm12.le).1
  have hU_pos : 0 < U := by linarith
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨m, _, hpm⟩; exact (mem_dyadicPrimes.mp hpm).2.2
  have hQ_gt : ∀ p ∈ Q, 2 ^ mLo < p := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨m, hmI, hpm⟩
    have h1 : 2 ^ mLo ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Ico.mp hmI).1
    have h2 : 2 ^ m < p := (mem_dyadicPrimes.mp hpm).1
    omega
  have hQ_le : ∀ p ∈ Q, p ≤ 2 ^ mHi := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨m, hmI, hpm⟩
    have h1 : p ≤ 2 ^ (m + 1) := (mem_dyadicPrimes.mp hpm).2.1
    have h2 : 2 ^ (m + 1) ≤ 2 ^ mHi := Nat.pow_le_pow_right (by norm_num) (by have := (Finset.mem_Ico.mp hmI).2; omega)
    omega
  have hQcop : ∀ p ∈ Q, Nat.Coprime p W := fun p hp =>
    coprime_primorialW_of_gt (hQp p hp) (lt_trans hw_lt (hQ_gt p hp))
  let Iorig := (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W)
  let ω : ℕ → ℝ := fun a => ∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0
  let B_tk : ℝ := (1 / U) * ∑ a ∈ Iorig,
    ((W : ℝ) / (Nat.totient W : ℝ)) * (ω a / SQ) * fLog3 x a * uWeight a
  -- Step 1: Insert `ω a / SQ` via `turan_kubilius_dyadic_L1`
  have hstep1 : |avgW W m₁ m₂ x - B_tk| ≤ 32 / Real.sqrt SQ := by
    have hrew : avgW W m₁ m₂ x - B_tk =
        (1 / U) * ∑ a ∈ Iorig,
          ((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a := by
      unfold avgW; dsimp [B_tk, Iorig]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hSQ_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / U)]
    have hsum_abs :
        |∑ a ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a| ≤
        (8 / Real.sqrt SQ) * harmIco m₁ m₂ := by
      have hsplit : ∑ a ∈ Iorig,
            |((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a| =
          ∑ m ∈ Finset.Ico m₁ m₂,
            ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W),
              |((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a| := by
        dsimp [Iorig]
        simp_rw [Finset.sum_filter]
        exact sum_Ioc_dyadic_split hm12.le _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hsplit]
      have hdyad : ∀ m ∈ Finset.Ico m₁ m₂,
          ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W),
              |((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a| ≤
            (8 / Real.sqrt SQ) * (1 / (m : ℝ)) := by
        intro m hmI
        have hm_ge : m₁ ≤ m := (Finset.mem_Ico.mp hmI).1
        have hm2 : 2 ≤ m := le_trans hm₁_ge2 hm_ge
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have h2m_ge : 2 ^ m₁ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge
        have h2succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have htk := turan_kubilius_dyadic_L1 W (2 ^ m) (by omega) (Nat.one_le_pow m 2 (by norm_num))
          Q hQp hQcop
        have hfac1 : ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 : W * (W + 1) ≤ Nat.totient W * 2 ^ m := by
            have h2p : 1 ≤ 2 ^ mHi := Nat.one_le_pow mHi 2 (by norm_num)
            have : W * (W + 1) ≤ W * (W + 1) * 2 ^ mHi := Nat.le_mul_of_pos_right _ h2p
            exact this.trans (hM_dvd.trans (Nat.mul_le_mul_left _ h2m_ge))
          exact_mod_cast h1
        have hfac2 :
            (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2) /
              ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ)) ≤ SQ := by
          rw [div_le_iff₀ (by positivity)]
          have hgeR : ((2 ^ m₁ : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_ge
          have hmul : (Nat.totient W : ℝ) * ((2 ^ m₁ : ℕ) : ℝ) * SQ ≤
              (Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ) * SQ := by gcongr
          linarith
        have htk_clean :
            ((W : ℝ) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) *
              ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W), |ω a - SQ| ≤
              2 * Real.sqrt SQ := by
          rw [h2succ]
          refine htk.trans ?_
          have hprod : (1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) *
              (SQ + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2) /
                ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) ≤ 4 * SQ := by
            have h1 : 1 + ((W : ℝ) * ((W : ℝ) + 1)) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ)) ≤ 2 := by
              linarith [hfac1]
            have h2 : SQ + (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2) /
                ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ)) ≤ 2 * SQ := by
              linarith [hfac2]
            have hm := mul_le_mul h1 h2 (by positivity) (by norm_num)
            linarith
          refine (Real.sqrt_le_sqrt hprod).trans ?_
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc
          ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W),
              |((W : ℝ) / (Nat.totient W : ℝ)) * ((SQ - ω a) / SQ) * fLog3 x a * uWeight a|
            ≤ ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W),
                ((4 / ((m : ℝ) * SQ)) *
                  (((W : ℝ) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) * |ω a - SQ|)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hu_le := uWeight_le_dyadic hm2 (Finset.mem_filter.mp ha).1
              have ha2 : 2 ≤ a := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm2; omega
              rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div,
                abs_of_pos hW_pos, abs_of_pos hφ_pos,
                abs_of_pos hSQ_pos, abs_of_nonneg (uWeight_nonneg ha2), abs_sub_comm]
              have hbound1 : |fLog3 x a| * uWeight a ≤ 4 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
                have h := mul_le_mul (hf2 a) hu_le (uWeight_nonneg ha2) (by norm_num)
                have hr : (2 : ℝ) * (2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ))) = 4 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
                  ring
                linarith
              have hfac_eq :
                  ((W : ℝ) / (Nat.totient W : ℝ)) * (|ω a - SQ| / SQ) * |fLog3 x a| * uWeight a =
                  (((W : ℝ) / (Nat.totient W : ℝ)) * (|ω a - SQ| / SQ)) * (|fLog3 x a| * uWeight a) := by
                ring
              rw [hfac_eq]
              have hmul := mul_le_mul_of_nonneg_left hbound1 (by positivity :
                0 ≤ ((W : ℝ) / (Nat.totient W : ℝ)) * (|ω a - SQ| / SQ))
              have hrhs : ((W : ℝ) / (Nat.totient W : ℝ)) * (|ω a - SQ| / SQ) *
                  (4 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ))) =
                  (4 / ((m : ℝ) * SQ)) * (((W : ℝ) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) * |ω a - SQ|) := by
                ring
              linarith
          _ = (4 / ((m : ℝ) * SQ)) *
                (((W : ℝ) / ((Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ))) *
                  ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W), |ω a - SQ|) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (4 / ((m : ℝ) * SQ)) * (2 * Real.sqrt SQ) :=
              mul_le_mul_of_nonneg_left htk_clean (by positivity)
          _ = (8 / Real.sqrt SQ) * (1 / (m : ℝ)) := by
              have hsq : Real.sqrt SQ * Real.sqrt SQ = SQ := Real.mul_self_sqrt hSQ_pos.le
              field_simp [hm_pos.ne', hSQ_pos.ne', (Real.sqrt_pos.mpr hSQ_pos).ne']
              nlinarith [hsq]
      calc
        ∑ m ∈ Finset.Ico m₁ m₂, _ ≤ ∑ m ∈ Finset.Ico m₁ m₂, ((8 / Real.sqrt SQ) * (1 / (m : ℝ))) :=
          Finset.sum_le_sum hdyad
        _ = (8 / Real.sqrt SQ) * harmIco m₁ m₂ := by unfold harmIco; rw [← Finset.mul_sum]
    calc
      (1 / U) * _ ≤ (1 / U) * ((8 / Real.sqrt SQ) * harmIco m₁ m₂) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ ≤ 32 / Real.sqrt SQ := by
        rw [one_div_mul_eq_div, div_le_iff₀ hU_pos]
        have h1 : (8 / Real.sqrt SQ) * harmIco m₁ m₂ = (32 / Real.sqrt SQ) * ((1 / 4 : ℝ) * harmIco m₁ m₂) := by
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hU_lo (by positivity)
  -- Step 2: Expand `ω a`, reindex `a = p * a'`, and shift to `Iorig`
  let B_re : ℝ := (1 / (U * SQ)) * ∑ p ∈ Q, (1 / (p : ℝ)) *
    ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x (p * a') * uWeight a'
  have hB_tk_expand : B_tk = (1 / (U * SQ)) * ∑ p ∈ Q,
      ∑ a ∈ Iorig.filter (fun a => p ∣ a),
        ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a := by
    dsimp [B_tk, ω]
    have hpt : ∀ a ∈ Iorig,
        ((W : ℝ) / (Nat.totient W : ℝ)) * ((∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0) / SQ) *
          fLog3 x a * uWeight a =
        (1 / SQ) * ∑ p ∈ Q, if p ∣ a then ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a else 0 := by
      intro a _
      have hfac :
          ((W : ℝ) / (Nat.totient W : ℝ)) * ((∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0) / SQ) *
            fLog3 x a * uWeight a =
          (1 / SQ) * ((((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a) *
            ∑ p ∈ Q, if p ∣ a then (1 : ℝ) else 0) := by ring
      rw [hfac, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, one_div_mul_one_div]
    congr 1; refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
  have hstep2 :
      |B_tk - B_re| ≤ 14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) := by
    rw [hB_tk_expand]; dsimp [B_re]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (U * SQ)), ← Finset.sum_sub_distrib]
    have hU_shift_le : UWeight (2 ^ (m₁ - mHi)) (2 ^ m₂) ≤ 3 * U := by
      have hu : Finset.Ioc (2 ^ (m₁ - mHi)) (2 ^ m₂) =
          Finset.Ioc (2 ^ (m₁ - mHi)) (2 ^ m₁) ∪ Finset.Ioc (2 ^ m₁) (2 ^ m₂) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_union]
        have h1 : 2 ^ (m₁ - mHi) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ m₁ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hm12.le
        omega
      have hd : Disjoint (Finset.Ioc (2 ^ (m₁ - mHi)) (2 ^ m₁)) (Finset.Ioc (2 ^ m₁) (2 ^ m₂)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      have hU_eq : UWeight (2 ^ (m₁ - mHi)) (2 ^ m₂) = UWeight (2 ^ (m₁ - mHi)) (2 ^ m₁) + U := by
        dsimp [U, UWeight]; rw [hu, Finset.sum_union hd]
      have hhead : UWeight (2 ^ (m₁ - mHi)) (2 ^ m₁) ≤ 2 := by
        have h1 := (UWeight_bounds (show 2 ≤ m₁ - mHi by omega) (show m₁ - mHi ≤ m₁ by omega)).2
        have h2 : harmIco (m₁ - mHi) m₁ ≤ ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) := by
          unfold harmIco
          calc
            ∑ m ∈ Finset.Ico (m₁ - mHi) m₁, (1 : ℝ) / (m : ℝ)
              ≤ ∑ _m ∈ Finset.Ico (m₁ - mHi) m₁, (1 : ℝ) / ((m₁ - mHi : ℕ) : ℝ) :=
                Finset.sum_le_sum fun m hmI =>
                  one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m₁ - mHi))
                    (by exact_mod_cast (Finset.mem_Ico.mp hmI).1)
            _ = (mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                have : m₁ - (m₁ - mHi) = mHi := by omega
                rw [this]; ring
        have hrat : (mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast (by omega : 0 < m₁ - mHi))).mpr (by exact_mod_cast (by omega : mHi ≤ m₁ - mHi))
        linarith
      linarith
    have hsum_le :
        |∑ p ∈ Q,
          (∑ a ∈ Iorig.filter (fun a => p ∣ a), ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a -
            (1 / (p : ℝ)) * ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x (p * a') * uWeight a')| ≤
        SQ * (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * U) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ p ∈ Q, _ ≤ ∑ p ∈ Q,
            ((1 / (p : ℝ)) * (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * U)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hfilt_eq : Iorig.filter (fun a => p ∣ a) =
              (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W ∧ p ∣ a) := by
            ext a; simp only [Iorig, Finset.mem_filter]; tauto
          rw [hfilt_eq]
          have hre := reindexed_prime_shift_diff (W := W) (m₁ := m₁) (m₂ := m₂) (mP := mHi) (p := p)
            (by omega) (by omega) hm12 (hQp p hp).two_le (hQ_le p hp) (hQcop p hp) (fLog3 x) hf2
          change |∑ a ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W ∧ p ∣ a),
              ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a * uWeight a -
            (1 / (p : ℝ)) * ∑ a' ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a' => Nat.Coprime a' W),
              ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x (p * a') * uWeight a'| ≤ _
          refine hre.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1 / (p : ℝ)))
          have hrat_nn : 0 ≤ (mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ) := by positivity
          have h34 : ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mHi)) (2 ^ m₂) +
              4 * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) ≤
              7 * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * U := by
            nlinarith [hU_shift_le, hU1, hrat_nn]
          have hmul := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 2 * ((W : ℝ) / (Nat.totient W : ℝ)))
          linarith
        _ = SQ * (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * U) := by
            rw [← Finset.sum_mul]
    calc
      (1 / (U * SQ)) * _ ≤ (1 / (U * SQ)) * (SQ * (14 * ((W : ℝ) / (Nat.totient W : ℝ)) *
          ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) * U)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) := by
        field_simp [hU_pos.ne', hSQ_pos.ne']
  -- Step 3: Swap `(p, a')`, apply `approx_func_eq` for `¬ p ∣ a'`, bound `p ∣ a'` tail
  have hstep3 :
      |B_re + avgW W m₁ m₂ x| ≤
        16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) / SQ +
        128 / (SQ * ((2 ^ mLo : ℕ) : ℝ)) := by
    have hrew : B_re + avgW W m₁ m₂ x =
        (1 / (U * SQ)) * ∑ a' ∈ Iorig,
          (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
            ∑ p ∈ Q, (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p)) := by
      dsimp [B_re]; unfold avgW
      have hA_rew : (1 / U) * ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a' * uWeight a' =
          (1 / (U * SQ)) * ∑ a' ∈ Iorig,
            (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
              ∑ p ∈ Q, (1 / (p : ℝ)) * fLog3 x a' := by
        have h1 : ∀ a' ∈ Iorig,
            (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') * ∑ p ∈ Q, (1 / (p : ℝ)) * fLog3 x a' =
              SQ * (((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x a' * uWeight a') := fun a' _ => by
          rw [← Finset.sum_mul]; dsimp [SQ]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; field_simp [hU_pos.ne', hSQ_pos.ne']
      have hB_rew : (1 / (U * SQ)) * ∑ p ∈ Q, (1 / (p : ℝ)) *
            ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * fLog3 x (p * a') * uWeight a' =
          (1 / (U * SQ)) * ∑ a' ∈ Iorig,
            (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
              ∑ p ∈ Q, (1 / (p : ℝ)) * fLog3 x (a' * p) := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        refine Finset.sum_congr rfl fun p _ => by rw [mul_comm p a']; ring
      rw [hB_rew, hA_rew, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (U * SQ))]
    have hsplit_a : ∀ a' ∈ Iorig,
        |∑ p ∈ Q, (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| ≤
          (6 * Real.sqrt (harmIco mLo mHi) + δ) +
          ∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ)) := by
      intro a' ha'
      have hunion : Q = Q.filter (fun p => ¬ p ∣ a') ∪ Q.filter (fun p => p ∣ a') := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (Q.filter (fun p => ¬ p ∣ a')) (Q.filter (fun p => p ∣ a')) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hbiU :
          ∑ p ∈ Q.filter (fun p => ¬ p ∣ a'), (1 / (p : ℝ)) * |fLog3 x a' + fLog3 x (a' * p)| =
            ∑ m ∈ Finset.Ico mLo mHi,
              ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a'),
                (1 / (p : ℝ)) * |fLog3 x a' + fLog3 x (a' * p)| := by
        dsimp [Q]
        rw [Finset.filter_biUnion, Finset.sum_biUnion]
        intro i _ j _ hij
        exact Finset.disjoint_filter_filter (disjoint_dyadicPrimes hij)
      have hndvd : |∑ p ∈ Q.filter (fun p => ¬ p ∣ a'), (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| ≤
          6 * Real.sqrt (harmIco mLo mHi) + δ := by
        calc
          |∑ p ∈ Q.filter (fun p => ¬ p ∣ a'), (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))|
            ≤ ∑ p ∈ Q.filter (fun p => ¬ p ∣ a'), |(1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ Q.filter (fun p => ¬ p ∣ a'), (1 / (p : ℝ)) * |fLog3 x a' + fLog3 x (a' * p)| :=
              Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ 6 * Real.sqrt (harmIco mLo mHi) + δ := by rw [hbiU]; exact hafe_all a' ha'
      have hdvd : |∑ p ∈ Q.filter (fun p => p ∣ a'), (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| ≤
          ∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ))]
        have h4 : |fLog3 x a' + fLog3 x (a' * p)| ≤ 4 := by
          linarith [abs_add_le (fLog3 x a') (fLog3 x (a' * p)), hf2 a', hf2 (a' * p)]
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (p : ℝ))
        have hr : (1 / (p : ℝ)) * 4 = 4 / (p : ℝ) := by ring
        linarith
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
      exact (abs_add_le _ _).trans (add_le_add hndvd hdvd)
    have hwt_total :
        ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' ≤ 4 * harmIco m₁ m₂ := by
      have hsplit : ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' =
          ∑ m ∈ Finset.Ico m₁ m₂,
            ∑ a' ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a' => Nat.Coprime a' W ∧ 1 ∣ a'),
              ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' := by
        dsimp [Iorig]; simp_rw [one_dvd, and_true, Finset.sum_filter]
        exact sum_Ioc_dyadic_split hm12.le _
      rw [hsplit]; unfold harmIco; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hmI => ?_
      have hm_ge : m₁ ≤ m := (Finset.mem_Ico.mp hmI).1
      have hbig : W * (W + 1) * 1 ≤ Nat.totient W * 2 ^ m := by
        have h2p : 1 ≤ 2 ^ mHi := Nat.one_le_pow mHi 2 (by norm_num)
        have h1 : W * (W + 1) * 1 ≤ W * (W + 1) * 2 ^ mHi := Nat.mul_le_mul_left _ h2p
        exact h1.trans (hM_dvd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm_ge)))
      have hbd := coprime_dvd_dyadic_uWeight_sum_le (by omega) le_rfl (Nat.coprime_one_left W)
        (le_trans hm₁_ge2 hm_ge) hbig
      simp only [Nat.cast_one, mul_one] at hbd
      have hr : 4 * (1 / (m : ℝ)) = 4 / (m : ℝ) := by ring
      linarith
    have hwt_dvd :
        ∑ a' ∈ Iorig, (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
          (∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ))) ≤
        (32 / ((2 ^ mLo : ℕ) : ℝ)) * harmIco m₁ m₂ := by
      have hswap :
          ∑ a' ∈ Iorig, (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
            (∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ))) =
          ∑ p ∈ Q, (4 / (p : ℝ)) * ∑ a' ∈ Iorig.filter (fun a' => p ∣ a'),
            ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' := by
        have h1 : ∀ a' ∈ Iorig,
            (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
              (∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ))) =
            ∑ p ∈ Q, if p ∣ a' then (4 / (p : ℝ)) * (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') else 0 := by
          intro a' _; rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Finset.mul_sum, Finset.sum_filter (s := Iorig)]
      rw [hswap]
      have hp_bound : ∀ p ∈ Q,
          ∑ a' ∈ Iorig.filter (fun a' => p ∣ a'), ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' ≤
            (4 / (p : ℝ)) * harmIco m₁ m₂ := by
        intro p hp
        have hsplit : ∑ a' ∈ Iorig.filter (fun a' => p ∣ a'), ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' =
            ∑ m ∈ Finset.Ico m₁ m₂,
              ∑ a' ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a' => Nat.Coprime a' W ∧ p ∣ a'),
                ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' := by
          dsimp [Iorig]
          have hfeq : ((Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W)).filter (fun a => p ∣ a) =
              (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W ∧ p ∣ a) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [hfeq]; simp_rw [Finset.sum_filter]
          exact sum_Ioc_dyadic_split hm12.le _
        rw [hsplit]; unfold harmIco; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hmI => ?_
        have hm_ge : m₁ ≤ m := (Finset.mem_Ico.mp hmI).1
        have hbig : W * (W + 1) * p ≤ Nat.totient W * 2 ^ m := by
          exact (Nat.mul_le_mul_left _ (hQ_le p hp)).trans
            (hM_dvd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm_ge)))
        have hbd := coprime_dvd_dyadic_uWeight_sum_le (by omega) (hQp p hp).pos (hQcop p hp)
          (le_trans hm₁_ge2 hm_ge) hbig
        have hr : 4 / (p : ℝ) * (1 / (m : ℝ)) = 4 / ((m : ℝ) * (p : ℝ)) := by ring
        linarith
      calc
        ∑ p ∈ Q, (4 / (p : ℝ)) * ∑ a' ∈ Iorig.filter (fun a' => p ∣ a'),
              ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a'
          ≤ ∑ p ∈ Q, (4 / (p : ℝ)) * ((4 / (p : ℝ)) * harmIco m₁ m₂) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hp_bound p hp) (by positivity)
        _ = 16 * harmIco m₁ m₂ * ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 16 * harmIco m₁ m₂ * (2 / ((2 ^ mLo : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_dyadic_le (by omega) hmLH.le)
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity))
        _ = (32 / ((2 ^ mLo : ℕ) : ℝ)) * harmIco m₁ m₂ := by ring
    have hbig_sum :
        |∑ a' ∈ Iorig, (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
          ∑ p ∈ Q, (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| ≤
        (4 * (6 * Real.sqrt (harmIco mLo mHi) + δ) + 32 / ((2 ^ mLo : ℕ) : ℝ)) * harmIco m₁ m₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt_abs : ∀ a' ∈ Iorig,
          |(((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
            ∑ p ∈ Q, (1 / (p : ℝ)) * (fLog3 x a' + fLog3 x (a' * p))| ≤
          (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') * (6 * Real.sqrt (harmIco mLo mHi) + δ) +
          (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
            ∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ)) := by
        intro a' ha'
        have ha2 : 2 ≤ a' := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1).1
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm₁_ge2; omega
        have hwnn : 0 ≤ ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a' :=
          mul_nonneg (by positivity) (uWeight_nonneg ha2)
        rw [abs_mul, abs_of_nonneg hwnn, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hsplit_a a' ha') hwnn
      calc
        ∑ a' ∈ Iorig, _ ≤
            (∑ a' ∈ Iorig, (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a')) *
              (6 * Real.sqrt (harmIco mLo mHi) + δ) +
            ∑ a' ∈ Iorig, (((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') *
              ∑ p ∈ Q.filter (fun p => p ∣ a'), (4 / (p : ℝ)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt_abs
        _ ≤ (4 * harmIco m₁ m₂) * (6 * Real.sqrt (harmIco mLo mHi) + δ) +
            (32 / ((2 ^ mLo : ℕ) : ℝ)) * harmIco m₁ m₂ := by
          exact add_le_add (mul_le_mul_of_nonneg_right hwt_total (by positivity)) hwt_dvd
        _ = (4 * (6 * Real.sqrt (harmIco mLo mHi) + δ) + 32 / ((2 ^ mLo : ℕ) : ℝ)) * harmIco m₁ m₂ := by
          ring
    have hT_div_U : harmIco m₁ m₂ / U ≤ 4 := by
      rw [div_le_iff₀ hU_pos]; linarith
    calc
      (1 / (U * SQ)) * _
        ≤ (1 / (U * SQ)) * ((4 * (6 * Real.sqrt (harmIco mLo mHi) + δ) + 32 / ((2 ^ mLo : ℕ) : ℝ)) *
            harmIco m₁ m₂) := mul_le_mul_of_nonneg_left hbig_sum (by positivity)
      _ = ((4 * (6 * Real.sqrt (harmIco mLo mHi) + δ) + 32 / ((2 ^ mLo : ℕ) : ℝ)) / SQ) *
            (harmIco m₁ m₂ / U) := by field_simp [hU_pos.ne', hSQ_pos.ne']
      _ ≤ ((4 * (6 * Real.sqrt (harmIco mLo mHi) + δ) + 32 / ((2 ^ mLo : ℕ) : ℝ)) / SQ) * 4 :=
          mul_le_mul_of_nonneg_left hT_div_U (by positivity)
      _ = 16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) / SQ + 128 / (SQ * ((2 ^ mLo : ℕ) : ℝ)) := by ring
  -- Combine Steps 1, 2, 3 via triangle inequality on `2 * avgW = (avgW - B_tk) + (B_tk - B_re) + (B_re + avgW)`
  have h2eq : 2 * avgW W m₁ m₂ x = (avgW W m₁ m₂ x - B_tk) + (B_tk - B_re) + (B_re + avgW W m₁ m₂ x) := by
    ring
  have h2abs : 2 * |avgW W m₁ m₂ x| = |2 * avgW W m₁ m₂ x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h2abs, h2eq]
  have ht1 := abs_add_le ((avgW W m₁ m₂ x - B_tk) + (B_tk - B_re)) (B_re + avgW W m₁ m₂ x)
  have ht2 := abs_add_le (avgW W m₁ m₂ x - B_tk) (B_tk - B_re)
  linarith

end

end MrtTt2018
