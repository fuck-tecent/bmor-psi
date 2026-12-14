import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SelbergRoughCount










namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section




lemma card_divisors_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hSub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun xy => xy.1 * xy.2) := by
    intro d hd
    have hdDvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let d₁ : ℕ := Nat.gcd d a
    let d₂ : ℕ := d / d₁
    have hd1DvdD : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd1DvdA : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' hd1DvdD
    have hd1Pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (by omega)
    have hcop : Nat.Coprime d₂ (a / d₁) := by
      have h1 := Nat.coprime_div_gcd_div_gcd hd1Pos
      exact h1
    have hd2Dvd : d₂ ∣ (a / d₁) * b := by
      have h1 : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [hmul, ← mul_assoc, Nat.mul_div_cancel' hd1DvdA]
        exact hdDvd
      exact (mul_dvd_mul_iff_left hd1Pos.ne').mp h1
    have hd2DvdB : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd2Dvd
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1DvdA, by omega⟩,
        Nat.mem_divisors.mpr ⟨hd2DvdB, by omega⟩⟩, hmul⟩
  calc
    (a * b).divisors.card
        ≤ ((a.divisors ×ˢ b.divisors).image (fun xy => xy.1 * xy.2)).card := Finset.card_le_card hSub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _



lemma sum_divisors_pow_div_le (k : ℕ) :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k) / (n : ℝ)) ≤
        (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro X _
    simp
  | succ k ih =>
    intro X hX
    have hHnn : 0 ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity

    have hExpand :
        (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (k + 1)) / (n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 X,
          ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k) / ((d * m : ℕ) : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 X,
          ((n.divisors.card : ℝ) ^ (k + 1)) / (n : ℝ) =
            ∑ d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k) / (n : ℝ) := by
        intro n _
        rw [pow_succ', Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
      rw [Finset.sum_congr rfl h1]

      have hSwap :
          (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            if d ∣ n then ((n.divisors.card : ℝ) ^ k) / (n : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdvd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hnX⟩, hdvd⟩
        · rintro ⟨_, hdvd⟩
          exact ⟨hdvd, by omega⟩
      rw [hSwap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdPos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hm1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
        exact Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hnX⟩
      · intro a ha b hb hab
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
        rw [← h1, ← h2, hab]
      · intro m hm
        obtain ⟨hm1, hmLe⟩ := Finset.mem_Icc.mp hm
        have hdmLe : d * m ≤ X := (Nat.mul_le_mul_left d hmLe).trans (Nat.mul_div_le X d)
        have hdm1 : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdm1, hdmLe⟩, dvd_mul_right d m⟩,
          Nat.mul_div_cancel_left m hdPos⟩
      · intro n hn
        have hmul := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
        rw [hmul]
    rw [hExpand]
    calc
      (∑ d ∈ Finset.Icc 1 X,
          ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k) / ((d * m : ℕ) : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 X,
              (((d.divisors.card : ℝ) ^ k) / (d : ℝ)) *
                (∑ m ∈ Finset.Icc 1 (X / d), ((m.divisors.card : ℝ) ^ k) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hSub := card_divisors_mul_le hd1 hm1
            have hPow : ((d * m).divisors.card : ℝ) ^ k ≤
                (d.divisors.card : ℝ) ^ k * (m.divisors.card : ℝ) ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSub) k
            have hcast : ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by push_cast; rfl
            rw [hcast, div_mul_div_comm]
            exact div_le_div_of_nonneg_right hPow (by positivity)
      _ ≤ ∑ d ∈ Finset.Icc 1 X,
            (((d.divisors.card : ℝ) ^ k) / (d : ℝ)) *
              (∑ m ∈ Finset.Icc 1 X, ((m.divisors.card : ℝ) ^ k) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self X d)) (fun _ _ _ => by positivity)
      _ = (∑ d ∈ Finset.Icc 1 X, ((d.divisors.card : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul, sq]
      _ ≤ ((∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (ih X hX) 2
      _ = (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul, pow_succ]



lemma sum_divisors_pow_le (k : ℕ) :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
        (X : ℝ) * (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro X hX
    have hH1 : (1 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) := by
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_refl 1, hX⟩
      have := Finset.single_le_sum (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
        (fun _ _ => by positivity) h1mem
      simpa using this
    simp only [pow_zero, pow_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg X) hH1
  | succ k ih =>
    intro X hX
    have hExpand :
        (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (k + 1))) =
        ∑ d ∈ Finset.Icc 1 X,
          ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k) := by
      have h1 : ∀ n ∈ Finset.Icc 1 X,
          ((n.divisors.card : ℝ) ^ (k + 1)) = ∑ _d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k) := by
        intro n _; rw [pow_succ', Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1]
      have hSwap :
          (∑ n ∈ Finset.Icc 1 X, ∑ _d ∈ n.divisors, ((n.divisors.card : ℝ) ^ k)) =
          ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            if d ∣ n then ((n.divisors.card : ℝ) ^ k) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdvd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hnX⟩, hdvd⟩
        · rintro ⟨_, hdvd⟩
          exact ⟨hdvd, by omega⟩
      rw [hSwap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdPos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hm1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
        exact Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hnX⟩
      · intro a ha b hb hab
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
        rw [← h1, ← h2, hab]
      · intro m hm
        obtain ⟨hm1, hmLe⟩ := Finset.mem_Icc.mp hm
        have hdmLe : d * m ≤ X := (Nat.mul_le_mul_left d hmLe).trans (Nat.mul_div_le X d)
        have hdm1 : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdm1, hdmLe⟩, dvd_mul_right d m⟩,
          Nat.mul_div_cancel_left m hdPos⟩
      · intro n hn
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
    rw [hExpand]
    let H : ℝ := ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)
    have hHnn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
    calc
      (∑ d ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X / d), (((d * m).divisors.card : ℝ) ^ k))
          ≤ ∑ d ∈ Finset.Icc 1 X,
              ((d.divisors.card : ℝ) ^ k) * (∑ m ∈ Finset.Icc 1 (X / d), ((m.divisors.card : ℝ) ^ k)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm => ?_
            have hSub := card_divisors_mul_le (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hm).1
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSub) k
      _ ≤ ∑ d ∈ Finset.Icc 1 X,
            ((d.divisors.card : ℝ) ^ k) * (((X : ℝ) / (d : ℝ)) * H ^ (2 ^ k)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            have hXd1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le (Finset.mem_Icc.mp hd).1).mpr
              (by simpa using (Finset.mem_Icc.mp hd).2)
            have hSubH : (∑ m ∈ Finset.Icc 1 (X / d), (1 : ℝ) / (m : ℝ)) ≤ H :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self X d))
                (fun _ _ _ => by positivity)
            have hDivLe : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdPos]; exact_mod_cast Nat.div_mul_le_self X d
            exact (ih (X / d) hXd1).trans (mul_le_mul hDivLe
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSubH (2 ^ k))
              (by positivity) (by positivity))
      _ = (X : ℝ) * H ^ (2 ^ k) * (∑ d ∈ Finset.Icc 1 X, ((d.divisors.card : ℝ) ^ k) / (d : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (X : ℝ) * H ^ (2 ^ k) * H ^ (2 ^ k) :=
            mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le k X hX) (by positivity)
      _ = (X : ℝ) * H ^ (2 ^ (k + 1)) := by
            rw [mul_assoc, ← pow_add, pow_succ, mul_two]


lemma sum_divisors_pow_le_log (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ k)) ≤
      (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k) := by
  have h1 := sum_divisors_pow_le k X hX
  have h2 := harmonic_le_log_add_one hX
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 (2 ^ k)) (Nat.cast_nonneg X))




def moebiusTrunc (y : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ y then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp


private lemma one_sub_zeta_mul_moebiusTrunc_eq_zero {y n : ℕ} (hn : n ≤ y) :
    ((1 : ArithmeticFunction ℝ) - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc y) n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · change (1 : ArithmeticFunction ℝ) n -
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc y) n = 0
    rw [ArithmeticFunction.mul_apply]
    have hEq : (∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.1 * moebiusTrunc y x.2) =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2Le : x.2 ≤ n := by
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1Pos : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
        nlinarith
      simp only [moebiusTrunc, ArithmeticFunction.coe_mk, hx2Le.trans hn, ite_true,
        ArithmeticFunction.intCoe_apply]
    rw [hEq, ArithmeticFunction.coe_zeta_mul_coe_moebius, sub_self]


lemma arith_pow_eq_zero_of_vanish_pos {f : ArithmeticFunction ℝ} {y : ℕ} (hy : 1 ≤ y)
    (hf : ∀ m, m ≤ y → f m = 0) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ n : ℕ, n ≤ y ^ k → (f ^ k) n = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    rw [pow_one] at hn ⊢
    exact hf n hn
  | succ m hm ih =>
    intro n hn
    rw [pow_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    by_cases hx2 : x.2 ≤ y
    · rw [hf x.2 hx2, mul_zero]
    · have hx2Gt : y < x.2 := lt_of_not_ge hx2
      have hx1Le : x.1 ≤ y ^ m := by
        by_contra! hx1Gt
        have h1 : y ^ m * y < x.1 * x.2 := by
          have hyPos : 0 < y := by omega
          have hStep1 : y ^ m * y < x.1 * y := Nat.mul_lt_mul_of_pos_right hx1Gt hyPos
          have hStep2 : x.1 * y < x.1 * x.2 := Nat.mul_lt_mul_of_pos_left hx2Gt (by omega)
          exact hStep1.trans hStep2
        rw [← pow_succ, hmul] at h1
        omega
      rw [ih x.1 hx1Le, zero_mul]




theorem heathBrown_identity {k y n : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) (hn : n ≤ y ^ k) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
          (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            (moebiusTrunc y) ^ j) n := by
  let g : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc y

  have hConvZero : (ArithmeticFunction.vonMangoldt * (1 - g) ^ k) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hmul, _hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2Le : x.2 ≤ n := by
      have hx1Pos : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
      nlinarith
    rw [arith_pow_eq_zero_of_vanish_pos hy (fun m hm => one_sub_zeta_mul_moebiusTrunc_eq_zero hm)
      hk x.2 (hx2Le.trans hn), mul_zero]

  have hBinom : (1 - g) ^ k = (1 : ArithmeticFunction ℝ) +
      ∑ j ∈ Finset.Icc 1 k, ((-1 : ArithmeticFunction ℝ) ^ j * (Nat.choose k j : ArithmeticFunction ℝ)) * (g ^ j) := by
    rw [sub_eq_add_neg, add_comm (1 : ArithmeticFunction ℝ) (-g), add_pow]
    have hSplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hSplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul g, mul_pow]
    ring
  rw [hBinom, mul_add, mul_one, Finset.mul_sum] at hConvZero
  have hNegApply : ∀ (f : ArithmeticFunction ℝ) (a : ℕ), (-f) a = -(f a) := fun f a =>
    eq_neg_of_add_eq_zero_right (by rw [← add_apply, add_neg_cancel]; rfl)
  have hNatCastApply : ∀ (m a : ℕ), (m : ArithmeticFunction ℝ) a = if a = 1 then (m : ℝ) else 0 := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [Nat.cast_succ, add_apply, ih, ArithmeticFunction.one_apply]
      split_ifs <;> push_cast <;> ring
  have hIntCastApply : ∀ (c : ℤ) (a : ℕ), (c : ArithmeticFunction ℝ) a = if a = 1 then (c : ℝ) else 0 := by
    intro c a
    cases c with
    | ofNat m =>
      simpa using hNatCastApply m a
    | negSucc m =>
      rw [Int.cast_negSucc, hNegApply, hNatCastApply (m + 1) a]
      split_ifs <;> simp
  have hIntMul : ∀ (c : ℤ) (f : ArithmeticFunction ℝ) (m : ℕ),
      ((c : ArithmeticFunction ℝ) * f) m = (c : ℝ) * f m := by
    intro c f m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [ArithmeticFunction.mul_apply]
      rw [Finset.sum_eq_single (1, m)]
      · simp [hIntCastApply]
      · rintro ⟨a, b⟩ hab hne
        have ha1 : a ≠ 1 := by
          intro h1; subst h1
          have hb : b = m := by simpa using (Nat.mem_divisorsAntidiagonal.mp hab).1
          exact hne (Prod.ext rfl hb)
        have hc0 : (c : ArithmeticFunction ℝ) a = 0 := by
          simp [hIntCastApply, ha1]
        rw [hc0, zero_mul]
      · intro hnot
        exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul m, hm0⟩) hnot
  have hEval : ArithmeticFunction.vonMangoldt n +
      ∑ j ∈ Finset.Icc 1 k,
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (ArithmeticFunction.vonMangoldt * g ^ j) n = 0 := by
    have hSumEval : ∀ (s : Finset ℕ) (F : ℕ → ArithmeticFunction ℝ),
        (∑ j ∈ s, F j) n = ∑ j ∈ s, F j n := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]
    have h1 : (ArithmeticFunction.vonMangoldt +
        ∑ j ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt *
          (((-1 : ArithmeticFunction ℝ) ^ j * (Nat.choose k j : ArithmeticFunction ℝ)) * g ^ j)) n =
        ArithmeticFunction.vonMangoldt n +
        ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (ArithmeticFunction.vonMangoldt * g ^ j) n := by
      rw [add_apply, hSumEval]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hCast : ((-1 : ArithmeticFunction ℝ) ^ j * (Nat.choose k j : ArithmeticFunction ℝ)) =
          (((-1 : ℤ) ^ j * (Nat.choose k j : ℤ) : ℤ) : ArithmeticFunction ℝ) := by
        push_cast; rfl
      rw [hCast, ← mul_assoc, mul_comm ArithmeticFunction.vonMangoldt, mul_assoc, hIntMul]
      push_cast; rfl
    rw [← h1]
    exact hConvZero
  have hTerm : ∀ j ∈ Finset.Icc 1 k,
      (ArithmeticFunction.vonMangoldt * g ^ j) n =
        (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
          (moebiusTrunc y) ^ j) n := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hEq : ArithmeticFunction.vonMangoldt * g ^ j =
        ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
          (moebiusTrunc y) ^ j := by
      dsimp [g]
      rw [mul_pow]
      have hZetaSplit : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j =
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rw [hZetaSplit, ← mul_assoc, ← mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
    rw [hEq]
  have hSign : ∀ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    ring
  have hNegSum : ∑ j ∈ Finset.Icc 1 k,
      ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (ArithmeticFunction.vonMangoldt * g ^ j) n =
      -(∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
          (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            (moebiusTrunc y) ^ j) n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hSign j hj, hTerm j hj]; ring
  linarith [hEval, hNegSum]





lemma buchstab_step_indicator {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) {n : ℕ} (hn : 1 ≤ n) :
    (if IsRoughGt z₂ n then (1 : ℝ) else 0) =
      (if IsRoughGt z₁ n then (1 : ℝ) else 0) -
        ∑ p ∈ (Finset.Icc 2 n).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ) ∧ (p : ℝ) ≤ z₂ ∧ p ∣ n),
          if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0 := by
  by_cases h2 : IsRoughGt z₂ n
  · have h1 : IsRoughGt z₁ n := fun p hpr hdvd => lt_of_le_of_lt hz (h2 p hpr hdvd)
    have hEmpty : (Finset.Icc 2 n).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ) ∧ (p : ℝ) ≤ z₂ ∧ p ∣ n) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hpr _ hpLe hdvd
      exact not_lt.mpr hpLe (h2 p hpr hdvd)
    rw [hEmpty, Finset.sum_empty, sub_zero]
    simp only [h1, h2, ite_true]
  · by_cases h1 : IsRoughGt z₁ n
    ·

      have hnNe1 : n ≠ 1 := by
        intro heq; subst heq; apply h2; intro p hpr hdvd
        exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (not_le.mpr hpr.one_lt)
      let p₀ : ℕ := n.minFac
      have hp0Pr : p₀.Prime := Nat.minFac_prime hnNe1
      have hp0Dvd : p₀ ∣ n := Nat.minFac_dvd n
      have hp0Gt : z₁ < (p₀ : ℝ) := h1 p₀ hp0Pr hp0Dvd
      have hp0Le : (p₀ : ℝ) ≤ z₂ := by
        by_contra! hgt
        apply h2
        intro p hpr hdvd
        have hle : p₀ ≤ p := Nat.minFac_le_of_dvd hpr.two_le hdvd
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
      have hp0Mem : p₀ ∈ (Finset.Icc 2 n).filter (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ) ∧ (p : ℝ) ≤ z₂ ∧ p ∣ n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp0Pr.two_le, Nat.le_of_dvd (by omega) hp0Dvd⟩,
          hp0Pr, hp0Gt, hp0Le, hp0Dvd⟩
      have hp0Rough : IsRoughGe (p₀ : ℝ) (n / p₀) := by
        intro q hqPr hqDvd
        have hqDvdN : q ∣ n := hqDvd.trans (Nat.div_dvd_of_dvd hp0Dvd)
        exact_mod_cast Nat.minFac_le_of_dvd hqPr.two_le hqDvdN
      have hSumEq : (∑ p ∈ (Finset.Icc 2 n).filter
            (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ) ∧ (p : ℝ) ≤ z₂ ∧ p ∣ n),
            if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · simp only [hp0Rough, ite_true]
        · intro p hp hne
          obtain ⟨_, hpPr, _, _, hpDvd⟩ := Finset.mem_filter.mp hp
          have hpGt : p₀ < p := lt_of_le_of_ne (Nat.minFac_le_of_dvd hpPr.two_le hpDvd) hne.symm
          have hp0DvdDiv : p₀ ∣ n / p := by
            have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hne.symm
            have h1' : p₀ ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpDvd]; exact hp0Dvd
            exact hcop.dvd_of_dvd_mul_left h1'
          have hNotRough : ¬ IsRoughGe (p : ℝ) (n / p) := by
            intro hr
            have := hr p₀ hp0Pr hp0DvdDiv
            have : p ≤ p₀ := by exact_mod_cast this
            omega
          simp only [hNotRough, ite_false]
        · intro habs; exact absurd hp0Mem habs
      rw [hSumEq]
      simp only [h1, h2, ite_true, ite_false, sub_self]
    ·
      have hnNe1 : n ≠ 1 := by
        intro heq; subst heq; apply h1; intro p hpr hdvd
        exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (not_le.mpr hpr.one_lt)
      let p₀ : ℕ := n.minFac
      have hp0Pr : p₀.Prime := Nat.minFac_prime hnNe1
      have hp0Dvd : p₀ ∣ n := Nat.minFac_dvd n
      have hp0Le : (p₀ : ℝ) ≤ z₁ := by
        by_contra! hgt
        apply h1
        intro p hpr hdvd
        have hle : p₀ ≤ p := Nat.minFac_le_of_dvd hpr.two_le hdvd
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
      have hSumZero : (∑ p ∈ (Finset.Icc 2 n).filter
            (fun p : ℕ => p.Prime ∧ z₁ < (p : ℝ) ∧ (p : ℝ) ≤ z₂ ∧ p ∣ n),
            if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨_, hpPr, hpGt, _, hpDvd⟩ := Finset.mem_filter.mp hp
        have hpNe : p₀ ≠ p := by
          intro heq; subst heq; linarith
        have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hpNe
        have hp0DvdDiv : p₀ ∣ n / p := by
          have : p₀ ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpDvd]; exact hp0Dvd
          exact hcop.dvd_of_dvd_mul_left this
        have hNotRough : ¬ IsRoughGe (p : ℝ) (n / p) := by
          intro hr
          have := hr p₀ hp0Pr hp0DvdDiv
          linarith
        simp only [hNotRough, ite_false]
      rw [hSumZero]
      simp only [h1, h2, ite_false, sub_zero]





lemma sum_alternating_choose (r K : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) =
      (-1 : ℝ) ^ K * (Nat.choose (r - 1) K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hr1 : r = (r - 1) + 1 := by omega
    have hPascal : Nat.choose r (k + 1) = Nat.choose (r - 1) k + Nat.choose (r - 1) (k + 1) := by
      conv_lhs => rw [hr1]
      exact Nat.choose_succ_succ (r - 1) k
    rw [hPascal, Nat.cast_add, pow_succ]
    ring



def brunWeight (z : ℝ) (K : ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ K then
    (ArithmeticFunction.moebius d : ℝ)
  else 0


lemma sum_divisors_brunWeight (z : ℝ) (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, brunWeight z K d) =
      let S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
      if S.card = 0 then (1 : ℝ)
      else (-1 : ℝ) ^ K * (Nat.choose (S.card - 1) K : ℝ) := by
  dsimp only
  set S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  have hn0 : n ≠ 0 := by omega

  let GoodD := n.divisors.filter (fun d => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ K)
  have hFilter : (∑ d ∈ n.divisors, brunWeight z K d) =
      ∑ d ∈ GoodD, (ArithmeticFunction.moebius d : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => rfl
  rw [hFilter]
  let PowK := S.powerset.filter (fun E => E.card ≤ K)
  have hBij : GoodD = PowK.image (fun E => ∏ p ∈ E, p) := by
    ext d
    simp only [GoodD, PowK, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hdDiv, hsq, hsm, hcard⟩
      refine ⟨d.primeFactors, ⟨?_, hcard⟩, ?_⟩
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.mem_divisors.mp hdDiv).1
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn0⟩, hsm p hp⟩
      · exact Nat.prod_primeFactors_of_squarefree hsq
    · rintro ⟨E, ⟨hES, hcard⟩, rfl⟩
      have hEpr : ∀ p ∈ E, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1
      have hSq : Squarefree (∏ p ∈ E, p) := by
        have hAux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert q t hqt ih =>
            intro hT
            rw [Finset.prod_insert hqt]
            have hqPr := hT q (Finset.mem_insert_self _ _)
            have htPr : ∀ p ∈ t, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
            exact (Nat.squarefree_mul hcop).mpr ⟨hqPr.squarefree, ih htPr⟩
        exact hAux E hEpr
      have hpf : (∏ p ∈ E, p).primeFactors = E := Nat.primeFactors_prod hEpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_, hn0⟩, hSq, ?_, by rw [hpf]; exact hcard⟩
      · have hProdDvd : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ∣ n) → (∏ p ∈ T, p) ∣ n := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert q t hqt ih =>
            intro hT
            rw [Finset.prod_insert hqt]
            have hq := hT q (Finset.mem_insert_self _ _)
            have ht := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hq.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr (fun h => hqt (h ▸ hp))
            exact hcop.mul_dvd_of_dvd_of_dvd hq.2 ht
        exact hProdDvd E fun p hp => ⟨hEpr p hp, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1⟩
      · intro p hp; rw [hpf] at hp; exact (Finset.mem_filter.mp (hES hp)).2
  rw [hBij, Finset.sum_image]
  · have hMob : ∀ E ∈ PowK, (ArithmeticFunction.moebius (∏ p ∈ E, p) : ℝ) = (-1 : ℝ) ^ E.card := by
      intro E hE
      have hES : E ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hEpr : ∀ p ∈ E, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hES hp)).1
      induction E using Finset.induction_on with
      | empty => simp
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt, Finset.card_insert_of_notMem hqt]
        have hqPr := hEpr q (Finset.mem_insert_self _ _)
        have htPr : ∀ p ∈ t, p.Prime := fun p hp => hEpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
        have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [hmul, Int.cast_mul, ArithmeticFunction.moebius_apply_prime hqPr]
        have htMem : t ∈ PowK := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.subset_insert q t).trans hES),
           (Finset.card_le_card (Finset.subset_insert q t)).trans (Finset.mem_filter.mp hE).2⟩
        rw [ih htMem (Finset.subset_insert q t |>.trans hES) htPr, pow_succ]
        push_cast; ring
    rw [Finset.sum_congr rfl hMob]

    have hGroup : (∑ E ∈ PowK, (-1 : ℝ) ^ E.card) =
        ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
      have hFib := (Finset.sum_fiberwise_of_maps_to (s := PowK) (t := Finset.range (K + 1))
        (g := Finset.card) (f := fun E => (-1 : ℝ) ^ E.card)
        (fun E hE => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hE).2))).symm
      rw [hFib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLe : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hFiltEq : PowK.filter (fun E => E.card = j) = S.powersetCard j := by
        ext E; simp only [PowK, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hjLe⟩, h2⟩
      rw [hFiltEq]
      have hConst : ∀ E ∈ S.powersetCard j, (-1 : ℝ) ^ E.card = (-1 : ℝ) ^ j := fun E hE => by
        rw [(Finset.mem_powersetCard.mp hE).2]
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hGroup]
    by_cases h0 : S.card = 0
    · simp only [h0, ite_true]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
        simp [this]
      · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h0'
    · simp only [h0, ite_false]
      exact sum_alternating_choose S.card K (Nat.pos_of_ne_zero h0)
  · intro E₁ h1 E₂ h2 heq
    have hE1pr : ∀ p ∈ E₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hp)).1
    have hE2pr : ∀ p ∈ E₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hp)).1
    have hpf1 : (∏ p ∈ E₁, p).primeFactors = E₁ := Nat.primeFactors_prod hE1pr
    have hpf2 : (∏ p ∈ E₂, p).primeFactors = E₂ := Nat.primeFactors_prod hE2pr
    dsimp only at heq
    rw [← hpf1, ← hpf2, heq]




lemma brunWeight_sieve_bounds (z : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (IsRoughGt z n → (∑ d ∈ n.divisors, brunWeight z (2 * m) d) = 1 ∧
                     (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) = 1) ∧
    (¬ IsRoughGt z n → (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) ≤ 0 ∧
                       0 ≤ (∑ d ∈ n.divisors, brunWeight z (2 * m) d)) := by
  have hEv := sum_divisors_brunWeight z (2 * m) hn
  have hOd := sum_divisors_brunWeight z (2 * m + 1) hn
  let S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  have hRoughIff : IsRoughGt z n ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hr p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      exact not_lt.mpr hle (hr p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf))
    · intro hempty p hpr hdvd
      by_contra! hle
      exact hempty p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, hle⟩)
  constructor
  · intro hr
    have h0 : S.card = 0 := hRoughIff.mp hr
    exact ⟨by simpa [S, h0] using hEv, by simpa [S, h0] using hOd⟩
  · intro hnr
    have hne : S.card ≠ 0 := fun h => hnr (hRoughIff.mpr h)
    have hOd' : (∑ d ∈ n.divisors, brunWeight z (2 * m + 1) d) =
        -((Nat.choose (S.card - 1) (2 * m + 1) : ℝ)) := by
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simpa [S, hne, h1] using hOd
    have hEv' : (∑ d ∈ n.divisors, brunWeight z (2 * m) d) =
        (Nat.choose (S.card - 1) (2 * m) : ℝ) := by
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      simpa [S, hne, h1] using hEv
    rw [hOd', hEv']
    exact ⟨by linarith [show (0 : ℝ) ≤ (Nat.choose (S.card - 1) (2 * m + 1) : ℝ) by positivity], by positivity⟩

end

end Conjectures.Goldbach.Maynard11over21
