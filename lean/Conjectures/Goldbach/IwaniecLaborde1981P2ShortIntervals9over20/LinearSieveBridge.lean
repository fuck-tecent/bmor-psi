import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost

open Finset Filter BigOperators
open Dyadic2k.RI
open MathlibNt.SieveTheory

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Abstract bilinear remainder hypothesis -/

def BilinearRemProp : Prop :=
  ∀ (ε : ℝ) (J : ℕ), 0 < ε → ε < 1 / 100 →
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      let r : ℕ := ⌈4 / ε⌉₊ + 4
      ∀ (x y : ℝ) (A B : ℕ) (c : ℕ → ℝ) (cost : ℝ),
        16 ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        1 ≤ A → 1 ≤ B →
        (A : ℝ) ≤ y * x ^ (-ε) → (B : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) →
        0 ≤ cost →
        Dyadic2k.RI.RealBilinearExpansion (Finset.Ioc 0 (A * B)) c A B J cost →
        |∑ d ∈ Finset.Ioc 0 (A * B), c d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
          C * cost * y * x ^ (-δ)

/-! ### 2. Elementary growth and dyadic-scale bounds -/

private lemma rpow_eventually_ge (α B : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → B ≤ x ^ α := by
  let X₀ : ℝ := max 16 ((max 1 B) ^ (1 / α))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : (max 1 B) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
  have hpow := Real.rpow_le_rpow (by positivity) hx1 hα.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact (le_max_right 1 B).trans hpow

private lemma log_pow_mul_rpow_neg_eventually (C δ ρ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hρ : 0 < ρ) (m : ℕ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * (Real.log x) ^ m * x ^ (-δ) ≤ ρ := by
  let α : ℝ := δ / (2 * ((m : ℝ) + 1))
  have hα : 0 < α := by dsimp [α]; positivity
  let K : ℝ := C * (1 / α) ^ m
  obtain ⟨X₁, hX₁, hpow⟩ := rpow_eventually_ge (δ / 2) ((K + 1) / ρ) (by positivity)
  refine ⟨X₁, hX₁, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog_le : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos α)
    rw [Real.log_rpow hxpos] at h1
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hlogm : (Real.log x) ^ m ≤ (1 / α) ^ m * x ^ ((m : ℝ) * α) := by
    calc
      (Real.log x) ^ m ≤ ((1 / α) * x ^ α) ^ m :=
        pow_le_pow_left₀ (Real.log_nonneg hx1) hlog_le m
      _ = (1 / α) ^ m * (x ^ α) ^ m := mul_pow _ _ _
      _ = (1 / α) ^ m * x ^ ((m : ℝ) * α) := by
        rw [← Real.rpow_natCast (x ^ α) m, ← Real.rpow_mul hxpos.le, mul_comm α]
  have hmα : (m : ℝ) * α ≤ δ / 2 := by
    dsimp [α]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hpowm : x ^ ((m : ℝ) * α) ≤ x ^ (δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hmα
  have hbound : C * (Real.log x) ^ m * x ^ (-δ) ≤ K * x ^ (-(δ / 2)) := by
    calc
      C * (Real.log x) ^ m * x ^ (-δ)
          ≤ C * ((1 / α) ^ m * x ^ (δ / 2)) * x ^ (-δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxpos.le _)
            refine mul_le_mul_of_nonneg_left ?_ hC
            exact hlogm.trans (mul_le_mul_of_nonneg_left hpowm (by positivity))
      _ = K * (x ^ (δ / 2) * x ^ (-δ)) := by dsimp [K]; ring
      _ = K * x ^ (-(δ / 2)) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hxδ : (K + 1) / ρ ≤ x ^ (δ / 2) := hpow x hx
  have hdiv : K * x ^ (-(δ / 2)) ≤ ρ := by
    rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
    have hmul := (div_le_iff₀ hρ).mp hxδ
    nlinarith
  exact hbound.trans hdiv

private lemma dyadic_top_bounds {x : ℝ} (hx : 16 ≤ x) :
    let K := Nat.log 2 ⌊x⌋₊ + 1
    ⌊x⌋₊ < 2 ^ K ∧ ((2 ^ K : ℕ) : ℝ) ≤ 2 * x ∧ 1 + (K : ℝ) ≤ 4 * Real.log x := by
  intro K
  have hx0 : 0 ≤ x := by linarith
  have hfl16 : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl0 : ⌊x⌋₊ ≠ 0 := by omega
  have hlt : ⌊x⌋₊ < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hle2 : 2 ^ K ≤ 2 * ⌊x⌋₊ := by
    dsimp [K]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hfl0)
  have hle2x : ((2 ^ K : ℕ) : ℝ) ≤ 2 * x := by
    calc
      ((2 ^ K : ℕ) : ℝ) ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle2
      _ = 2 * (⌊x⌋₊ : ℝ) := by push_cast; ring
      _ ≤ 2 * x := by linarith [Nat.floor_le hx0]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : 2 ≤ Real.log x := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h16eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hpowx : ((2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊)) ≤ x := by
    calc
      ((2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊)) = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl0
      _ ≤ x := Nat.floor_le hx0
  have hlogK : ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊)) hpowx
    rwa [Real.log_pow] at h
  have hKbound : 1 + (K : ℝ) ≤ 4 * Real.log x := by
    dsimp [K]
    push_cast
    have hnl : ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log x := by nlinarith
    linarith
  exact ⟨hlt, hle2x, hKbound⟩

private lemma rosserExpansionCost_nonneg (N r : ℕ) : 0 ≤ rosserExpansionCost N r := by
  unfold rosserExpansionCost
  have hlog : 0 ≤ Real.log (rosserGridModulus N r : ℝ) := Real.log_natCast_nonneg _
  positivity

private lemma sum_rosserExpansionCost_le {R : ℕ} {Ccost : ℝ}
    (hC : ∀ k : ℕ, (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val) ≤
      Ccost * (1 + (k : ℝ)) ^ ((R + 1) ^ 2))
    (hCnn : 0 ≤ Ccost) {x : ℝ} (hx : 16 ≤ x) :
    (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ (Nat.log 2 ⌊x⌋₊ + 1)) r.val) ≤
      (Ccost * 4 ^ ((R + 1) ^ 2)) * (Real.log x) ^ ((R + 1) ^ 2) := by
  set K := Nat.log 2 ⌊x⌋₊ + 1
  have hK := (dyadic_top_bounds hx).2.2
  calc
    (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ K) r.val)
        ≤ Ccost * (1 + (K : ℝ)) ^ ((R + 1) ^ 2) := hC K
    _ ≤ Ccost * (4 * Real.log x) ^ ((R + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK _) hCnn
    _ = (Ccost * 4 ^ ((R + 1) ^ 2)) * (Real.log x) ^ ((R + 1) ^ 2) := by
          rw [mul_pow]; ring

private lemma level_AB_setup {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ X₁ : ℝ, 16 ≤ X₁ ∧
      ∀ x y D : ℝ, X₁ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
        let A := ⌊y * x ^ (-ε)⌋₊
        let B := ⌊y * x ^ (-(5 : ℝ) / 14 - ε)⌋₊
        2 ≤ A ∧ 2 ≤ B ∧
        (A : ℝ) ≤ y * x ^ (-ε) ∧ (B : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) ∧
        (1 / 2) * (y * x ^ (-ε)) ≤ (A : ℝ) ∧
        (1 / 4) * D * x ^ ε ≤ ((A * B : ℕ) : ℝ) ∧
        x ^ ((2 : ℝ) / 5) ≤ D ∧ D ≤ x := by
  obtain ⟨X₁, hX₁, hpow⟩ := rpow_eventually_ge ((2 : ℝ) / 70) 4 (by norm_num)
  refine ⟨X₁, hX₁, fun x y D hx hy1 hy2 hD => ?_⟩
  intro A B
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hypos : 0 < y := (Real.rpow_pos_of_pos hxpos _).trans_le hy1
  have h4 : (4 : ℝ) ≤ x ^ ((2 : ℝ) / 70) := hpow x hx
  have hBval : (4 : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := by
    calc
      (4 : ℝ) ≤ x ^ ((2 : ℝ) / 70) := h4
      _ ≤ x ^ ((2 : ℝ) / 5 + (-(5 : ℝ) / 14 - ε)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ ((2 : ℝ) / 5) * x ^ (-(5 : ℝ) / 14 - ε) := Real.rpow_add hxpos _ _
      _ ≤ y * x ^ (-(5 : ℝ) / 14 - ε) :=
        mul_le_mul_of_nonneg_right hy1 (Real.rpow_nonneg hxpos.le _)
  have hAval : (4 : ℝ) ≤ y * x ^ (-ε) := by
    have hle : x ^ (-(5 : ℝ) / 14 - ε) ≤ x ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact hBval.trans (mul_le_mul_of_nonneg_left hle hypos.le)
  have hA2 : 2 ≤ A := Nat.le_floor (by norm_num; linarith)
  have hB2 : 2 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hAle : (A : ℝ) ≤ y * x ^ (-ε) := Nat.floor_le (by positivity)
  have hBle : (B : ℝ) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := Nat.floor_le (by positivity)
  have hAhalf : (1 / 2) * (y * x ^ (-ε)) ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (y * x ^ (-ε))
    change y * x ^ (-ε) < (A : ℝ) + 1 at hlt
    linarith
  have hBhalf : (1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε)) ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (y * x ^ (-(5 : ℝ) / 14 - ε))
    change y * x ^ (-(5 : ℝ) / 14 - ε) < (B : ℝ) + 1 at hlt
    linarith
  have hprod : (y * x ^ (-ε)) * (y * x ^ (-(5 : ℝ) / 14 - ε)) = D * x ^ ε := by
    rw [hD]
    have h1 : x ^ (-ε) * x ^ (-(5 : ℝ) / 14 - ε) = x ^ (-(5 : ℝ) / 14 - 3 * ε) * x ^ ε := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      congr 1; ring
    calc
      (y * x ^ (-ε)) * (y * x ^ (-(5 : ℝ) / 14 - ε))
          = y ^ 2 * (x ^ (-ε) * x ^ (-(5 : ℝ) / 14 - ε)) := by ring
      _ = y ^ 2 * (x ^ (-(5 : ℝ) / 14 - 3 * ε) * x ^ ε) := by rw [h1]
      _ = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) * x ^ ε := by ring
  have hAB : (1 / 4) * D * x ^ ε ≤ ((A * B : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc
      (1 / 4) * D * x ^ ε = ((1 / 2) * (y * x ^ (-ε))) * ((1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε))) := by
        rw [show ((1 / 2) * (y * x ^ (-ε))) * ((1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε))) =
          (1 / 4) * ((y * x ^ (-ε)) * (y * x ^ (-(5 : ℝ) / 14 - ε))) by ring, hprod]; ring
      _ ≤ (A : ℝ) * (B : ℝ) := mul_le_mul hAhalf hBhalf (by positivity) (by positivity)
  have hDlo : x ^ ((2 : ℝ) / 5) ≤ D := by
    rw [hD]
    have hy2' : x ^ ((4 : ℝ) / 5) ≤ y ^ 2 := by
      calc
        x ^ ((4 : ℝ) / 5) = (x ^ ((2 : ℝ) / 5)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
        _ ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy1 2
    calc
      x ^ ((2 : ℝ) / 5) ≤ x ^ ((4 : ℝ) / 5 + (-(5 : ℝ) / 14 - 3 * ε)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ ((4 : ℝ) / 5) * x ^ (-(5 : ℝ) / 14 - 3 * ε) := Real.rpow_add hxpos _ _
      _ ≤ y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) :=
        mul_le_mul_of_nonneg_right hy2' (Real.rpow_nonneg hxpos.le _)
  have hDhi : D ≤ x := by
    rw [hD]
    have hy2' : y ^ 2 ≤ x := by
      calc
        y ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ hypos.le hy2 2
        _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    have hneg : x ^ (-(5 : ℝ) / 14 - 3 * ε) ≤ 1 := by
      calc
        x ^ (-(5 : ℝ) / 14 - 3 * ε) ≤ x ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = 1 := Real.rpow_zero x
    calc
      y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) ≤ x * 1 :=
        mul_le_mul hy2' hneg (Real.rpow_nonneg hxpos.le _) hxpos.le
      _ = x := mul_one x
  exact ⟨hA2, hB2, hAle, hBle, hAhalf, hAB, hDlo, hDhi⟩

/-! ### 3. Prime-support and pointwise combination with `evenFilter` -/

private lemma hasPrimeSupport_mul {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g) :
    HasPrimeSupport (P ∪ Q) (f * g) := by
  intro n hn
  rw [convolution_apply] at hn
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hdn := Nat.mem_divisors.mp hd
  have heq : d * (n / d) = n := Nat.mul_div_cancel' hdn.1
  have hfd : f d ≠ 0 := left_ne_zero_of_mul hterm
  have hgd : g (n / d) ≠ 0 := right_ne_zero_of_mul hterm
  have hd0 : d ≠ 0 := fun h => hfd (by simp [h])
  have hq0 : n / d ≠ 0 := fun h => hgd (by simp [h])
  rw [← heq, Nat.primeFactors_mul hd0 hq0]
  exact Finset.union_subset_union (hf d hfd) (hg (n / d) hgd)

private lemma hasPrimeSupport_add {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) :
    HasPrimeSupport P (f + g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by rw [add_apply, h, hgn, add_zero])
  · exact hf n h hp

private lemma hasPrimeSupport_sub_local {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) :
    HasPrimeSupport P (f - g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by rw [sub_apply, h, hgn, sub_zero])
  · exact hf n h hp

private lemma sieveSetIndicator_union_local (P Q : Finset ℕ) (m : ℕ) :
    sieveSetIndicator P m * sieveSetIndicator Q m = sieveSetIndicator (P ∪ Q) m := by
  classical
  have h (p : ℕ) : p ∈ P ∪ Q ↔ p ∈ P ∨ p ∈ Q := Finset.mem_union
  have he : (∀ p ∈ P ∪ Q, ¬ p ∣ m) ↔ (∀ p ∈ P, ¬ p ∣ m) ∧ (∀ p ∈ Q, ¬ p ∣ m) := by
    simp only [h, or_imp, forall_and]
  unfold sieveSetIndicator
  by_cases hP : ∀ p ∈ P, ¬ p ∣ m <;> by_cases hQ : ∀ p ∈ Q, ¬ p ∣ m
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hP, hQ⟩), one_mul]
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right (fun h' => hQ (he.mp h').2), mul_zero]
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]

private lemma sieveSetIndicator_nonneg_local (P : Finset ℕ) (m : ℕ) :
    0 ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator; split_ifs <;> norm_num

private lemma presievedLower_full_pointwise {z₀ z D : ℕ} (hz : 3 ≤ z) (hzz : z₀ < z)
    (hD : 2 ≤ D) (hzD : z ≤ D)
    {sL sU : ArithmeticFunction ℝ}
    (hsLp : HasPrimeSupport (oddPrimesUpTo z₀) sL)
    (hsUp : HasPrimeSupport (oddPrimesUpTo z₀) sU)
    (hsPt : ∀ m, m ≠ 0 → divisorSum sL m ≤ sieveSetIndicator (oddPrimesUpTo z₀) m ∧
      sieveSetIndicator (oddPrimesUpTo z₀) m ≤ divisorSum sU m)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (↑(evenFilter * presievedLower sL sU
        (rosserArithmeticWeight (largeOddPrimes z₀ z) D false)
        (rosserArithmeticWeight (largeOddPrimes z₀ z) D true)) : ℕ → ℝ) m ≤
      if Nat.Coprime m (primorial z) then 1 else 0 := by
  let Q := largeOddPrimes z₀ z
  have hQpr : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hQL : HasPrimeSupport Q (rosserArithmeticWeight Q D false) := fun n hn =>
    (rosserArithmeticWeight_support Q D false hQpr hn).2.2.2
  have hQU : HasPrimeSupport Q (rosserArithmeticWeight Q D true) := fun n hn =>
    (rosserArithmeticWeight_support Q D true hQpr hn).2.2.2
  have hdisj1 : Disjoint (oddPrimesUpTo z₀) Q := disjoint_oddPrimesUpTo_largeOddPrimes z₀ z
  have hros := rosser_divisor_sum_sandwich Q D hm (fun p hp => (hQpr p hp).1)
    (fun p hp => (largeOddPrimes_mem hp).2.2.2.2.trans_le hzD) (by omega)
  have hoddPt := (presievedRosser_pointwise hdisj1 sL sU
    (rosserArithmeticWeight Q D false) (rosserArithmeticWeight Q D true)
    hsLp hsUp hQL hQU hm (hsPt m hm) hros).1
  have hoddSupp : HasPrimeSupport (oddPrimesUpTo z₀ ∪ Q)
      (presievedLower sL sU (rosserArithmeticWeight Q D false) (rosserArithmeticWeight Q D true)) := by
    unfold presievedLower
    exact hasPrimeSupport_add (hasPrimeSupport_mul hsUp hQL)
      (hasPrimeSupport_mul (hasPrimeSupport_sub_local hsLp hsUp) hQU)
  have hcop : ∀ a b : ℕ, evenFilter a ≠ 0 →
      presievedLower sL sU (rosserArithmeticWeight Q D false) (rosserArithmeticWeight Q D true) b ≠ 0 →
      a.Coprime b := fun _ _ ha hb =>
    coprime_of_disjoint_prime_support (disjoint_two_oddPrimes z₀ z) evenFilter_primeSupport hoddSupp ha hb
  rw [divisorSum_convolution_of_coprime hcop hm, evenFilter_divisorSum hm,
    ← sieveSetIndicator_range_primes_eq_coprime, ← prime_partition_union hz hzz,
    ← sieveSetIndicator_union_local]
  exact mul_le_mul_of_nonneg_left hoddPt (sieveSetIndicator_nonneg_local {2} m)

private lemma presievedUpper_full_pointwise {z₀ z D : ℕ} (hz : 3 ≤ z) (hzz : z₀ < z)
    (hD : 2 ≤ D) (hzD : z ≤ D)
    {sU : ArithmeticFunction ℝ}
    (hsUp : HasPrimeSupport (oddPrimesUpTo z₀) sU)
    (hsPt : ∀ m, m ≠ 0 → sieveSetIndicator (oddPrimesUpTo z₀) m ≤ divisorSum sU m) :
    HasPrimeSupport ((Finset.range z).filter Nat.Prime)
      (evenFilter * presievedUpper sU (rosserArithmeticWeight (largeOddPrimes z₀ z) D true)) ∧
    ∀ m, m ≠ 0 → (if Nat.Coprime m (primorial z) then 1 else 0) ≤
      divisorSum (↑(evenFilter * presievedUpper sU
        (rosserArithmeticWeight (largeOddPrimes z₀ z) D true)) : ℕ → ℝ) m := by
  let Q := largeOddPrimes z₀ z
  have hQpr : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hQU : HasPrimeSupport Q (rosserArithmeticWeight Q D true) := fun n hn =>
    (rosserArithmeticWeight_support Q D true hQpr hn).2.2.2
  have hdisj1 : Disjoint (oddPrimesUpTo z₀) Q := disjoint_oddPrimesUpTo_largeOddPrimes z₀ z
  have hoddSupp : HasPrimeSupport (oddPrimesUpTo z₀ ∪ Q)
      (presievedUpper sU (rosserArithmeticWeight Q D true)) :=
    hasPrimeSupport_mul hsUp hQU
  refine ⟨?_, ?_⟩
  · rw [← prime_partition_union hz hzz]
    exact hasPrimeSupport_mul evenFilter_primeSupport hoddSupp
  · intro m hm
    have hros := (rosser_divisor_sum_sandwich Q D hm (fun p hp => (hQpr p hp).1)
      (fun p hp => (largeOddPrimes_mem hp).2.2.2.2.trans_le hzD) (by omega)).2
    have hcop1 : ∀ a b : ℕ, sU a ≠ 0 → rosserArithmeticWeight Q D true b ≠ 0 → a.Coprime b :=
      fun _ _ ha hb => coprime_of_disjoint_prime_support hdisj1 hsUp hQU ha hb
    have hcop2 : ∀ a b : ℕ, evenFilter a ≠ 0 →
        presievedUpper sU (rosserArithmeticWeight Q D true) b ≠ 0 → a.Coprime b :=
      fun _ _ ha hb => coprime_of_disjoint_prime_support (disjoint_two_oddPrimes z₀ z)
        evenFilter_primeSupport hoddSupp ha hb
    rw [← sieveSetIndicator_range_primes_eq_coprime, ← prime_partition_union hz hzz,
      ← sieveSetIndicator_union_local, ← sieveSetIndicator_union_local]
    change sieveSetIndicator {2} m * (sieveSetIndicator (oddPrimesUpTo z₀) m * sieveSetIndicator Q m) ≤
      divisorSum (↑(evenFilter * presievedUpper sU (rosserArithmeticWeight Q D true)) : ℕ → ℝ) m
    rw [divisorSum_convolution_of_coprime hcop2 hm, evenFilter_divisorSum hm]
    change sieveSetIndicator {2} m * (sieveSetIndicator (oddPrimesUpTo z₀) m * sieveSetIndicator Q m) ≤
      sieveSetIndicator {2} m * divisorSum (↑(sU * rosserArithmeticWeight Q D true) : ℕ → ℝ) m
    rw [divisorSum_convolution_of_coprime hcop1 hm]
    refine mul_le_mul_of_nonneg_left ?_ (sieveSetIndicator_nonneg_local {2} m)
    exact vector_sieve_upper (sieveSetIndicator_nonneg_local (oddPrimesUpTo z₀) m)
      (sieveSetIndicator_nonneg_local Q m) (hsPt m hm) hros

/-! ### 4. Modular helpers for `siftSum_one_lower` -/

private lemma one_lower_main_estimate {y D η η₁ e ρ : ℝ} {z₀ z U Deff M : ℕ}
    (hypos : 0 < y) (hD1 : 1 ≤ D) (hη : 0 < η) (hη₁pos : 0 < η₁) (hη₁ : η₁ ≤ η / 8)
    (hη₁f : η₁ ≤ suzukiContinuousLowerFactor 6 / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hρf : ρ ≤ η / (4 * (suzukiContinuousLowerFactor 6 + 1)))
    (hexp : (Real.exp e - 1 + e * Real.exp e) * (suzukiContinuousUpperFactor 3 + η₁) ≤ η / 8)
    (hz3 : 3 ≤ z) (hzz₀ : z₀ < z) (hzEq : z = ⌈D ^ ((1 : ℝ) / 6)⌉₊)
    (h2UDeff : 2 * (U * Deff) ≤ M)
    (hlogD6big : 2 * Real.log 2 / ρ ≤ Real.log (D ^ ((1 : ℝ) / 6)))
    (hMertLo : (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) ≤ allPrimesProdLt z)
    (hMertHi : allPrimesProdLt z ≤ (1 + ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)))
    {sL sU : ArithmeticFunction ℝ}
    (hsLs : ∀ n, U < n → sL n = 0) (hsUs : ∀ n, U < n → sU n = 0)
    (hsLmass : natDivDensityProduct (oddPrimesUpTo z₀) * (1 - e * Real.exp e) ≤ natDivMass U sL)
    (hsUmass : natDivMass U sU ≤ natDivDensityProduct (oddPrimesUpTo z₀) * Real.exp e)
    (hsVle : natDivDensityProduct (oddPrimesUpTo z₀) ≤ natDivMass U sU)
    (hsLU : natDivMass U sL ≤ natDivMass U sU)
    (hrLo : natDivDensityProduct (largeOddPrimes z₀ z) * (suzukiContinuousLowerFactor 6 - η₁) ≤
      natDivMass Deff (rosserArithmeticWeight (largeOddPrimes z₀ z) Deff false))
    (hrUp : natDivMass Deff (rosserArithmeticWeight (largeOddPrimes z₀ z) Deff true) ≤
      natDivDensityProduct (largeOddPrimes z₀ z) * (suzukiContinuousUpperFactor 3 + η₁)) :
    let Q := largeOddPrimes z₀ z
    let w := evenFilter * presievedLower sL sU
      (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true)
    ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
      (suzukiContinuousLowerFactor 6 - η / 2) ≤ (y / 2) * natDivMass M w := by
  intro Q w
  set f₆ := suzukiContinuousLowerFactor 6
  set F₃ := suzukiContinuousUpperFactor 3
  have hf₆ : 0 < f₆ := suzukiLowerFactor_six_pos
  have hF₃ : 0 ≤ F₃ := suzukiUpperFactor_nonneg (by norm_num) (by norm_num)
  have hDpos : 0 < D := by linarith
  have hQprOdd : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hrLs : ∀ n, Deff < n → rosserArithmeticWeight Q Deff false n = 0 := fun n hn => by
    by_contra hne
    have := (rosserArithmeticWeight_support Q Deff false hQprOdd hne).2.2.1
    omega
  have hrUs : ∀ n, Deff < n → rosserArithmeticWeight Q Deff true n = 0 := fun n hn => by
    by_contra hne
    have := (rosserArithmeticWeight_support Q Deff true hQprOdd hne).2.2.1
    omega
  have hwOddSupp : ∀ n, U * Deff < n →
      presievedLower sL sU (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true) n = 0 :=
    fun n hn => by
      change (sU * rosserArithmeticWeight Q Deff false +
        (sL - sU) * rosserArithmeticWeight Q Deff true) n = 0
      rw [add_apply, convolution_support_le le_rfl hsUs hrLs n hn,
        convolution_support_le le_rfl
          (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs n hn, add_zero]
  have hMassEq : natDivMass M w =
      (1 / 2) * (natDivMass U sU * natDivMass Deff (rosserArithmeticWeight Q Deff false) +
        (natDivMass U sL - natDivMass U sU) * natDivMass Deff (rosserArithmeticWeight Q Deff true)) := by
    rw [natDivMass_convolution h2UDeff evenFilter_support hwOddSupp, evenFilter_natDivMass le_rfl]
    congr 1
    change natDivMass (U * Deff) (sU * rosserArithmeticWeight Q Deff false +
      (sL - sU) * rosserArithmeticWeight Q Deff true) = _
    rw [natDivMass_add, natDivMass_convolution le_rfl hsUs hrLs,
      natDivMass_convolution le_rfl
        (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs,
      natDivMass_sub]
  have hV1 : 0 ≤ natDivDensityProduct (oddPrimesUpTo z₀) :=
    natDivDensityProduct_nonneg _ (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hV2 : 0 ≤ natDivDensityProduct Q :=
    natDivDensityProduct_nonneg _ (fun p hp => (hQprOdd p hp).1.pos)
  have hComb := (presievedRosser_density_bounds hV1 hV2
    (show 0 ≤ f₆ - η₁ by linarith) (show 0 ≤ F₃ + η₁ by linarith)
    hsLmass hsUmass hsVle hsLU hrLo hrUp).1
  have hFactor : f₆ - η / 4 ≤ (f₆ - η₁) - (Real.exp e - 1 + e * Real.exp e) * (F₃ + η₁) := by
    linarith
  have hMassGe : allPrimesProdLt z * (f₆ - η / 4) ≤ natDivMass M w := by
    rw [hMassEq, ← allPrimesProdLt_eq_split hz3 hzz₀]
    calc
      (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q) * (f₆ - η / 4)
          = (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q * (f₆ - η / 4)) := by ring
      _ ≤ (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q *
            ((f₆ - η₁) - (Real.exp e - 1 + e * Real.exp e) * (F₃ + η₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactor (mul_nonneg hV1 hV2)) (by norm_num)
      _ ≤ (1 / 2) * (natDivMass U sU * natDivMass Deff (rosserArithmeticWeight Q Deff false) +
            (natDivMass U sL - natDivMass U sU) * natDivMass Deff (rosserArithmeticWeight Q Deff true)) :=
          mul_le_mul_of_nonneg_left hComb (by norm_num)
  have hlogD6pos : 0 < Real.log (D ^ ((1 : ℝ) / 6)) :=
    (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hρ).trans_le hlogD6big
  have hlogzpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogRatio : 1 - ρ / 2 ≤ Real.log (D ^ ((1 : ℝ) / 6)) / Real.log (z : ℝ) := by
    have hzle : (z : ℝ) ≤ 2 * D ^ ((1 : ℝ) / 6) := by
      rw [hzEq]
      have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hDpos.le ((1 : ℝ) / 6))
      have hge1 : 1 ≤ D ^ ((1 : ℝ) / 6) := Real.one_le_rpow hD1 (by norm_num)
      linarith
    have hlogzle : Real.log (z : ℝ) ≤ Real.log (D ^ ((1 : ℝ) / 6)) + Real.log 2 := by
      have h := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hzle
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hDpos _).ne'] at h
      linarith
    have hlogzbig : 2 * Real.log 2 / ρ ≤ Real.log (z : ℝ) :=
      hlogD6big.trans (Real.log_le_log (Real.rpow_pos_of_pos hDpos _) (hzEq ▸ Nat.le_ceil _))
    have hdiv : Real.log 2 / Real.log (z : ℝ) ≤ ρ / 2 := by
      rw [div_le_iff₀ hlogzpos]
      have := (div_le_iff₀ hρ).mp hlogzbig
      linarith
    rw [le_div_iff₀ hlogzpos, sub_mul, one_mul]
    have := (div_le_iff₀ hlogzpos).mp hdiv
    linarith
  have hMertGe : (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) ≤
      allPrimesProdLt z := by
    have h2 : (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) ≤
        Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hlogD6pos hlogzpos]
      have hmul := (le_div_iff₀ hlogzpos).mp hlogRatio
      nlinarith [Real.exp_pos (-Real.eulerMascheroniConstant)]
    have h3 : (1 - ρ) ≤ (1 - ρ / 2) * (1 - ρ / 2) := by nlinarith [sq_nonneg ρ]
    calc
      (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))
          ≤ (1 - ρ / 2) * ((1 - ρ / 2) *
              (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ allPrimesProdLt z := hMertLo
  have hρmul : ρ * (f₆ + 1) ≤ η / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (f₆ + 1))).mp hρf
    linarith
  by_cases hcase : 0 ≤ f₆ - η / 4
  · have hρf' : f₆ - η / 2 ≤ (1 - ρ) * (f₆ - η / 4) := by nlinarith
    calc
      ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
          (f₆ - η / 2)
          ≤ ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
              ((1 - ρ) * (f₆ - η / 4)) :=
            mul_le_mul_of_nonneg_left hρf' (by positivity)
      _ = (y / 2) * (((1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) /
              Real.log (D ^ ((1 : ℝ) / 6)))) * (f₆ - η / 4)) := by ring
      _ ≤ (y / 2) * (allPrimesProdLt z * (f₆ - η / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMertGe hcase) (by positivity)
      _ ≤ (y / 2) * natDivMass M w :=
            mul_le_mul_of_nonneg_left hMassGe (by positivity)
  · have hlogzge : Real.log (D ^ ((1 : ℝ) / 6)) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hDpos _) (hzEq ▸ Nat.le_ceil _)
    have hMertLe : allPrimesProdLt z ≤ 2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) := by
      have h2 : Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) ≤
          Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hlogD6pos hlogzge
      exact hMertHi.trans (mul_le_mul (by linarith) h2 (by positivity) (by norm_num))
    have h1 : (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) * (f₆ - η / 2) ≤
        allPrimesProdLt z * (f₆ - η / 4) := by
      have h2 := mul_le_mul_of_nonpos_right hMertLe (show f₆ - η / 4 ≤ 0 by linarith)
      have hbase : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)) := by positivity
      calc
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) * (f₆ - η / 2)
            ≤ (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6))) * (2 * (f₆ - η / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) hbase
        _ = (2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) * (f₆ - η / 4) := by ring
        _ ≤ allPrimesProdLt z * (f₆ - η / 4) := h2
    have h2 : ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
        (f₆ - η / 2) ≤ (y / 2) * (allPrimesProdLt z * (f₆ - η / 4)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hMassGe (by positivity))

/-! ### 5. Main Theorem 1: `siftSum_one_lower` -/

theorem siftSum_one_lower (hBil : BilinearRemProp)
    (ε η : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) (hη : 0 < η) :
    let r : ℕ := ⌈4 / ε⌉₊ + 4
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x y D : ℝ, X₀ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
        ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
          (suzukiContinuousLowerFactor 6 - η) ≤
        siftSum (fWeight r x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ := by
  classical
  intro r
  set f₆ : ℝ := suzukiContinuousLowerFactor 6
  set F₃ : ℝ := suzukiContinuousUpperFactor 3
  have hf₆ : 0 < f₆ := suzukiLowerFactor_six_pos
  have hF₃ : 0 ≤ F₃ := suzukiUpperFactor_nonneg (by norm_num) (by norm_num)
  let η₁ : ℝ := min (f₆ / 2) (η / 8)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  let e : ℝ := min 1 (η / (48 * (F₃ + η₁ + 1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hexp_err : (Real.exp e - 1 + e * Real.exp e) * (F₃ + η₁) ≤ η / 8 := by
    have h1 : Real.exp e - 1 ≤ e * Real.exp e := by
      have hsub : 1 - e ≤ Real.exp (-e) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-e)
      have hmul := mul_le_mul_of_nonneg_right hsub (Real.exp_pos e).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp e ≤ 3 := by
      have h := Real.exp_le_exp.mpr (min_le_left 1 (η / (48 * (F₃ + η₁ + 1))))
      linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp e - 1 + e * Real.exp e ≤ 6 * e := by nlinarith
    have h5 : 48 * e * (F₃ + η₁ + 1) ≤ η := by
      have := (le_div_iff₀ (by positivity : 0 < 48 * (F₃ + η₁ + 1))).mp
        (min_le_right 1 (η / (48 * (F₃ + η₁ + 1))))
      linarith
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (by nlinarith)
  let ρ : ℝ := min (1 / 2) (η / (4 * (f₆ + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM, hSmall⟩ := exists_natDiv_smallPrime_sieve_weights e he
  let β₀ : ℝ := ε / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  let b : ℝ := β₀ / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let R : ℕ := ⌈1 / b⌉₊
  obtain ⟨δ, Cbil, hδ, hCbil, hBilApp⟩ := hBil ε (R + 2) hε hε'
  obtain ⟨Dlo, hDlo⟩ := eventually_atTop.mp (natDiv_rosser_lower_density (s := 6) (by norm_num) hη₁)
  obtain ⟨Dup, hDup⟩ := eventually_atTop.mp (natDiv_rosser_upper_density_uniform hη₁)
  obtain ⟨Z₀, _, hMert⟩ := allPrimesProdLt_asymptotic (ρ / 2) (by positivity)
  obtain ⟨Ccost, hCcost, hCostBd⟩ := rosserWholeCost_dyadic R
  obtain ⟨X₁, hX₁, hAB⟩ := level_AB_setup hε hε'
  obtain ⟨X₂, _, hpowβ⟩ := rpow_eventually_ge β₀ 2 hβ₀
  obtain ⟨X₃, _, hpowb⟩ := rpow_eventually_ge b (2 ^ b) hb
  obtain ⟨X₄, _, hpowD⟩ := rpow_eventually_ge ((2 : ℝ) / 5) (max (max 2 Dlo) Dup : ℝ) (by norm_num)
  obtain ⟨X₅, _, hpowZ⟩ := rpow_eventually_ge ((1 : ℝ) / 15) (max 3 Z₀ : ℝ) (by norm_num)
  obtain ⟨X₆, _, hpowGap⟩ := rpow_eventually_ge ((1 : ℝ) / 15 - β₀) 2 (by
    dsimp [β₀]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : ε / (2 * (M : ℝ)) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith)
  obtain ⟨X₇, _, hpowLev⟩ := rpow_eventually_ge (ε / 2) (16 * (2 : ℝ) ^ (R + 2)) (by positivity)
  obtain ⟨X₈, _, hpowA⟩ := rpow_eventually_ge ((2 : ℝ) / 5 - 3 * ε / 2) 4 (by linarith)
  obtain ⟨X₉, _, hlogZ⟩ := rpow_eventually_ge ((1 : ℝ) / 15) (Real.exp (2 * Real.log 2 / ρ)) (by norm_num)
  let Ctot : ℝ := Cbil * (3 * (Ccost * 4 ^ ((R + 1) ^ 2)))
  have hCtot : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  obtain ⟨X₁₀, _, hRemAbs⟩ := log_pow_mul_rpow_neg_eventually Ctot δ
    ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) hCtot hδ (by positivity) ((R + 1) ^ 2 + 1)
  let X₀ : ℝ := max (max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ X₆) (max X₇ X₈))) (max X₉ X₁₀)
  have hX₀16 : 16 ≤ X₀ :=
    hX₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨X₀, hX₀16, fun x y D hx hy1 hy2 hD => ?_⟩
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx3 : X₃ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx4 : X₄ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx5 : X₅ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx6 : X₆ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx7 : X₇ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx8 : X₈ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx9 : X₉ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx10 : X₁₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx16 : 16 ≤ x := hX₀16.trans hx
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := (Real.rpow_pos_of_pos hxpos _).trans_le hy1
  obtain ⟨hA2, hB2, hAle, hBle, hAhalf, hABle, hDloX, hDhiX⟩ := hAB x y D hx1 hy1 hy2 hD
  set A := ⌊y * x ^ (-ε)⌋₊
  set B := ⌊y * x ^ (-(5 : ℝ) / 14 - ε)⌋₊
  set K := Nat.log 2 ⌊x⌋₊ + 1
  have hK := dyadic_top_bounds hx16
  set z₀ := ⌊x ^ β₀⌋₊
  set U := z₀ ^ M
  set Deff := ⌈D⌉₊
  set z := ⌈D ^ ((1 : ℝ) / 6)⌉₊
  have hz₀2 : 2 ≤ z₀ := Nat.le_floor (by norm_num; exact hpowβ x hx2)
  have hUle : (U : ℝ) ≤ x ^ (ε / 2) := by
    dsimp [U, z₀]; rw [Nat.cast_pow]
    calc
      (⌊x ^ β₀⌋₊ : ℝ) ^ M ≤ (x ^ β₀) ^ M :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) M
      _ = x ^ (β₀ * (M : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      _ = x ^ (ε / 2) := by congr 1; dsimp [β₀]; field_simp [hMpos.ne']
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos _).trans_le hDloX
  have hDge2 : (2 : ℝ) ≤ D :=
    ((le_max_left (2 : ℝ) (Dlo : ℝ)).trans (le_max_left _ _)).trans ((hpowD x hx4).trans hDloX)
  have hD1 : 1 ≤ D := by linarith
  have hD6 : x ^ ((1 : ℝ) / 15) ≤ D ^ ((1 : ℝ) / 6) := by
    calc
      x ^ ((1 : ℝ) / 15) = (x ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_mul hxpos.le]; congr 1; norm_num
      _ ≤ D ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hDloX (by norm_num)
  have hzZ₀ : max 3 Z₀ ≤ z := by
    have h2 : ((max 3 Z₀ : ℕ) : ℝ) ≤ (z : ℝ) := by
      calc
        ((max 3 Z₀ : ℕ) : ℝ) = max (3 : ℝ) (Z₀ : ℝ) := by push_cast; rfl
        _ ≤ D ^ ((1 : ℝ) / 6) := (hpowZ x hx5).trans hD6
        _ ≤ (z : ℝ) := Nat.le_ceil _
    exact_mod_cast h2
  have hz3 : 3 ≤ z := (le_max_left 3 Z₀).trans hzZ₀
  have hzZ : Z₀ ≤ z := (le_max_right 3 Z₀).trans hzZ₀
  have hzz₀ : z₀ < z := by
    have h1 : x ^ β₀ < D ^ ((1 : ℝ) / 6) := by
      calc
        x ^ β₀ < 2 * x ^ β₀ := by linarith [Real.rpow_pos_of_pos hxpos β₀]
        _ ≤ x ^ ((1 : ℝ) / 15 - β₀) * x ^ β₀ := mul_le_mul_of_nonneg_right (hpowGap x hx6) (by positivity)
        _ = x ^ ((1 : ℝ) / 15) := by rw [← Real.rpow_add hxpos, sub_add_cancel]
        _ ≤ D ^ ((1 : ℝ) / 6) := hD6
    exact Nat.lt_ceil.mpr ((Nat.floor_le (by positivity)).trans_lt h1)
  have hDeffLo : max (max 2 Dlo) Dup ≤ Deff := by
    have h1 : ((max (max 2 Dlo) Dup : ℕ) : ℝ) ≤ (Deff : ℝ) := by
      calc
        ((max (max 2 Dlo) Dup : ℕ) : ℝ) = max (max (2 : ℝ) (Dlo : ℝ)) (Dup : ℝ) := by push_cast; rfl
        _ ≤ D := (hpowD x hx4).trans hDloX
        _ ≤ (Deff : ℝ) := Nat.le_ceil D
    exact_mod_cast h1
  have hDeff2 : 2 ≤ Deff := (le_max_left 2 Dlo).trans ((le_max_left _ _).trans hDeffLo)
  have hDeffDlo : Dlo ≤ Deff := (le_max_right 2 Dlo).trans ((le_max_left _ _).trans hDeffLo)
  have hDeffDup : Dup ≤ Deff := (le_max_right _ _).trans hDeffLo
  have hDeffLe2D : (Deff : ℝ) ≤ 2 * D := by
    have h := Nat.ceil_lt_add_one hDpos.le
    change (Deff : ℝ) < D + 1 at h
    linarith
  have hDeffK : Deff ≤ 2 ^ K := by
    have h1 : Deff ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact hDhiX.trans (Nat.lt_floor_add_one x).le)
    exact h1.trans hK.1
  have hzDeff : z ≤ Deff := Nat.ceil_mono (Real.rpow_le_self_of_one_le hD1 (by norm_num))
  have h2UA : 2 * U ≤ A := by
    have h1 : ((2 * U : ℕ) : ℝ) ≤ (A : ℝ) := by
      calc
        ((2 * U : ℕ) : ℝ) = 2 * (U : ℝ) := by push_cast; ring
        _ ≤ 2 * x ^ (ε / 2) := by linarith
        _ ≤ (1 / 2) * (y * x ^ (-ε)) := by
          have hstep : 4 * x ^ (ε / 2) ≤ y * x ^ (-ε) := by
            calc
              4 * x ^ (ε / 2) ≤ x ^ ((2 : ℝ) / 5 - 3 * ε / 2) * x ^ (ε / 2) :=
                mul_le_mul_of_nonneg_right (hpowA x hx8) (by positivity)
              _ = x ^ ((2 : ℝ) / 5) * x ^ (-ε) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
              _ ≤ y * x ^ (-ε) := mul_le_mul_of_nonneg_right hy1 (by positivity)
          linarith
        _ ≤ (A : ℝ) := hAhalf
    exact_mod_cast h1
  have hLevel : (2 * U) * (2 ^ (R + 2) * Deff) ≤ A * B := by
    have h1 : (((2 * U) * (2 ^ (R + 2) * Deff) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
      calc
        (((2 * U) * (2 ^ (R + 2) * Deff) : ℕ) : ℝ)
            = 2 * (U : ℝ) * ((2 : ℝ) ^ (R + 2) * (Deff : ℝ)) := by push_cast; ring
        _ ≤ 2 * x ^ (ε / 2) * ((2 : ℝ) ^ (R + 2) * (2 * D)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hDeffLe2D (by positivity))
              (by positivity) (by positivity)
        _ = (1 / 4) * D * ((16 * (2 : ℝ) ^ (R + 2)) * x ^ (ε / 2)) := by ring
        _ ≤ (1 / 4) * D * (x ^ (ε / 2) * x ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpowLev x hx7) (by positivity)) (by positivity)
        _ = (1 / 4) * D * x ^ ε := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ ((A * B : ℕ) : ℝ) := hABle
    exact_mod_cast h1
  obtain ⟨sL, sU, hsSupp, hsAbs, hsLp, hsUp, hsPt, hsLmass, hsUmass, hsVle, hsLU⟩ :=
    hSmall z₀ U hz₀2 le_rfl
  let Q := largeOddPrimes z₀ z
  let w := evenFilter * presievedLower sL sU
    (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true)
  have hQpr : ∀ p ∈ Q, p.Prime ∧ 2 < p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.2.1⟩
  have hQprOdd : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hQcut6 : ∀ p ∈ Q, p < ⌈(Deff : ℝ) ^ ((1 : ℝ) / 6)⌉₊ := fun p hp =>
    (largeOddPrimes_mem hp).2.2.2.2.trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow hDpos.le (Nat.le_ceil D) (by norm_num)))
  have hQcut3 : ∀ p ∈ Q, p < ⌈(Deff : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := fun p hp =>
    (hQcut6 p hp).trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Deff by omega)) (by norm_num)))
  have hQhead : ∀ p ∈ Q, p ^ 2 ≤ Deff := by
    intro p hp
    have hlt : (p : ℝ) < D ^ ((1 : ℝ) / 6) := Nat.lt_ceil.mp (largeOddPrimes_mem hp).2.2.2.2
    have hsq : ((p ^ 2 : ℕ) : ℝ) ≤ (Deff : ℝ) := by
      rw [Nat.cast_pow]
      calc
        (p : ℝ) ^ 2 ≤ (D ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg p) hlt.le 2
        _ = D ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; congr 1; norm_num
        _ ≤ D := Real.rpow_le_self_of_one_le hD1 (by norm_num)
        _ ≤ (Deff : ℝ) := Nat.le_ceil D
    exact_mod_cast hsq
  have hQrange : ∀ p ∈ Q, p.Prime ∧ (((2 ^ K : ℕ) : ℝ) ^ b) ≤ (p : ℝ) ∧ p ≤ 2 ^ K := by
    intro p hp
    have hm := largeOddPrimes_mem hp
    refine ⟨hm.1, ?_, (hm.2.2.2.2.le.trans hzDeff).trans hDeffK⟩
    have h2K : ((2 ^ K : ℕ) : ℝ) ^ b ≤ x ^ β₀ := by
      calc
        ((2 ^ K : ℕ) : ℝ) ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by positivity) hK.2.1 hb.le
        _ = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hxpos.le
        _ ≤ x ^ b * x ^ b := mul_le_mul_of_nonneg_right (hpowb x hx3) (by positivity)
        _ = x ^ β₀ := by rw [← Real.rpow_add hxpos]; congr 1; dsimp [b]; ring
    have hlt : x ^ β₀ < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show z₀ + 1 ≤ p by omega)
    push_cast at hle
    exact h2K.trans (hlt.le.trans hle)
  have hsLs : ∀ n, U < n → sL n = 0 := fun n hn => (hsSupp n (fun h => by omega)).1
  have hsUs : ∀ n, U < n → sU n = 0 := fun n hn => (hsSupp n (fun h => by omega)).2
  have h2UDeff : 2 * (U * Deff) ≤ A * B := by
    have hpow1 : 1 ≤ 2 ^ (R + 2) := Nat.one_le_pow _ _ (by norm_num)
    calc
      2 * (U * Deff) = (2 * U) * (1 * Deff) := by ring
      _ ≤ (2 * U) * (2 ^ (R + 2) * Deff) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow1)
      _ ≤ A * B := hLevel
  have hwSupp : ∀ n, A * B < n → w n = 0 := by
    refine convolution_support_le h2UDeff evenFilter_support (fun n hn => ?_)
    have hrLs : ∀ d, Deff < d → rosserArithmeticWeight Q Deff false d = 0 := fun d hd => by
      by_contra hne
      have := (rosserArithmeticWeight_support Q Deff false hQprOdd hne).2.2.1; omega
    have hrUs : ∀ d, Deff < d → rosserArithmeticWeight Q Deff true d = 0 := fun d hd => by
      by_contra hne
      have := (rosserArithmeticWeight_support Q Deff true hQprOdd hne).2.2.1; omega
    change (sU * rosserArithmeticWeight Q Deff false +
      (sL - sU) * rosserArithmeticWeight Q Deff true) n = 0
    rw [add_apply, convolution_support_le le_rfl hsUs hrLs n hn,
      convolution_support_le le_rfl
        (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs n hn, add_zero]
  have hfnn : ∀ t, 0 ≤ fWeight r x y t := (fWeight_props (by dsimp [r]; omega) hypos).1
  have hSieve := siftSum_one_lower_of_weight hfnn ⌊x⌋₊ (A * B) z (y / 2) w hwSupp
    (fun m hm => presievedLower_full_pointwise hz3 hzz₀ hDeff2 hzDeff hsLp hsUp hsPt hm)
  have hlogD6big : 2 * Real.log 2 / ρ ≤ Real.log (D ^ ((1 : ℝ) / 6)) := by
    have h := Real.log_le_log (Real.exp_pos _) ((hlogZ x hx9).trans hD6)
    rwa [Real.log_exp] at h
  have hMainGe := one_lower_main_estimate hypos hD1 hη hη₁ (min_le_right _ _) (min_le_left _ _)
    hρ (min_le_left _ _) (min_le_right _ _) hexp_err hz3 hzz₀ rfl h2UDeff hlogD6big
    (hMert z hzZ).1 (hMert z hzZ).2 hsLs hsUs hsLmass hsUmass hsVle hsLU
    (hDlo Deff hDeffDlo Q hQpr hQcut6) (hDup Deff hDeffDup 3 (by norm_num) (by norm_num) Q hQpr hQcut3)
  have hExp := evenFilter_presievedLower_real_expansion hb hDeff2 hDeffK le_rfl Q hQrange
    hQhead hLevel sL sU (Finset.Ioc 0 (A * B)) h2UA (by omega : 1 ≤ B) hsLs hsUs
    (fun n => (hsAbs n).1) (fun n => (hsAbs n).2)
  have hCostNN : 0 ≤ 3 * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r' _ => rosserExpansionCost_nonneg _ _)
  have hRem := hBilApp x y A B w _ hx16 hy1 hy2 (by omega) (by omega) hAle hBle hCostNN hExp
  have hCostLe := sum_rosserExpansionCost_le hCostBd hCcost hx16
  have hRemSmall : |∑ d ∈ Finset.Ioc 0 (A * B), w d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
      ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) * (η / 2) := by
    have hlogD6pos : 0 < Real.log (D ^ ((1 : ℝ) / 6)) :=
      Real.log_pos (Real.one_lt_rpow (by linarith) (by norm_num))
    have hlogD6x : Real.log (D ^ ((1 : ℝ) / 6)) ≤ Real.log x :=
      Real.log_le_log (Real.rpow_pos_of_pos hDpos _)
        ((Real.rpow_le_self_of_one_le hD1 (by norm_num)).trans hDhiX)
    have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : Cbil * (3 * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) * y * x ^ (-δ) ≤
        Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxpos.le _)
      refine mul_le_mul_of_nonneg_right ?_ hypos.le
      dsimp [Ctot]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCostLe (by norm_num : (0 : ℝ) ≤ 3)) hCbil.le
      linarith
    have h2 : Ctot * (Real.log x) ^ ((R + 1) ^ 2) * x ^ (-δ) ≤
        ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log x := by
      rw [le_div_iff₀ hlogxpos]
      have h3 := hRemAbs x hx10
      rw [pow_succ] at h3
      linarith
    have h3 : ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log x ≤
        ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (D ^ ((1 : ℝ) / 6)) :=
      div_le_div_of_nonneg_left (by positivity) hlogD6pos hlogD6x
    have h4 : Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ) ≤
        ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) * (η / 2) := by
      have hmul := mul_le_mul_of_nonneg_right (h2.trans h3) hypos.le
      calc
        Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ)
            = Ctot * (Real.log x) ^ ((R + 1) ^ 2) * x ^ (-δ) * y := by ring
        _ ≤ ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (D ^ ((1 : ℝ) / 6)) * y := hmul
        _ = ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) * (η / 2) := by ring
    exact (hRem.trans h1).trans h4
  have hAbsLo := (abs_le.mp hRemSmall).1
  linarith

/-! ### 6. Modular helpers for `siftSum_weighted_upper` -/

private lemma upper_box_s_bounds {x D δs : ℝ} {j m p zp : ℕ}
    (hxpos : 0 < x) (hlogxpos : 0 < Real.log x) (hDpos : 0 < D) (hδs5 : δs ≤ 5 / 1000)
    (h20log : 20 * Real.log 2 / Real.log x ≤ δs)
    (hpPr : p.Prime) (hlogp : Nat.log 2 p = j) (hlogz : Nat.log 2 zp = m)
    (hzp2 : 2 ≤ zp) (hzpX : x ^ ((1 : ℝ) / 20) ≤ (zp : ℝ))
    (hslo : 101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (zp : ℝ)) :
    let Pmax : ℕ := 2 ^ (j + 1)
    let zbin : ℕ := 2 ^ m
    let Dbox : ℕ := ⌈D / (Pmax : ℝ)⌉₊
    let s_p := Real.log (D / (p : ℝ)) / Real.log (zp : ℝ)
    let s'_p := Real.log (D / (Pmax : ℝ)) / Real.log (zp : ℝ)
    1005 / 1000 ≤ s'_p ∧ s'_p ≤ s_p ∧ s_p - s'_p ≤ δs ∧
    zbin ≤ Dbox ∧
    (∀ z₀ : ℕ, ∀ q ∈ largeOddPrimes z₀ zbin, q < ⌈(Dbox : ℝ) ^ (1 / s'_p)⌉₊) := by
  intro Pmax zbin Dbox s_p s'_p
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPr.pos
  have hPmaxPos : (0 : ℝ) < (Pmax : ℝ) := by dsimp [Pmax]; positivity
  have hzpPos : (0 : ℝ) < (zp : ℝ) := by exact_mod_cast (show 0 < zp by omega)
  have hlogzpPos : 0 < Real.log (zp : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zp by omega))
  have hlogzpBig : (1 / 20) * Real.log x ≤ Real.log (zp : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hzpX
    rwa [Real.log_rpow hxpos] at h
  have hPmaxBounds : (p : ℝ) < (Pmax : ℝ) ∧ (Pmax : ℝ) ≤ 2 * (p : ℝ) := by
    have hlt : p < Pmax := by dsimp [Pmax]; exact hlogp ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    have hge : 2 ^ j ≤ p := hlogp ▸ Nat.pow_log_le_self 2 hpPr.ne_zero
    have h2 : Pmax = 2 * 2 ^ j := by dsimp [Pmax]; rw [pow_succ, mul_comm]
    have hge2 : Pmax ≤ 2 * p := h2 ▸ Nat.mul_le_mul_left 2 hge
    exact ⟨by exact_mod_cast hlt, by exact_mod_cast hge2⟩
  have hdivBounds : D / (2 * (p : ℝ)) ≤ D / (Pmax : ℝ) ∧ D / (Pmax : ℝ) ≤ D / (p : ℝ) :=
    ⟨div_le_div_of_nonneg_left hDpos.le hPmaxPos hPmaxBounds.2,
      div_le_div_of_nonneg_left hDpos.le hpPos hPmaxBounds.1.le⟩
  have hlogDiff : Real.log (D / (p : ℝ)) - Real.log 2 ≤ Real.log (D / (Pmax : ℝ)) ∧
      Real.log (D / (Pmax : ℝ)) ≤ Real.log (D / (p : ℝ)) := by
    refine ⟨?_, Real.log_le_log (by positivity) hdivBounds.2⟩
    have h1 := Real.log_le_log (by positivity : 0 < D / (2 * (p : ℝ))) hdivBounds.1
    rw [show D / (2 * (p : ℝ)) = (D / (p : ℝ)) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)] at h1
    exact h1
  have hsp_le : s'_p ≤ s_p := div_le_div_of_nonneg_right hlogDiff.2 hlogzpPos.le
  have hdiff_le : s_p - s'_p ≤ δs := by
    dsimp [s_p, s'_p]
    rw [← sub_div]
    calc
      (Real.log (D / (p : ℝ)) - Real.log (D / (Pmax : ℝ))) / Real.log (zp : ℝ)
          ≤ Real.log 2 / Real.log (zp : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hlogDiff.1]) hlogzpPos.le
      _ ≤ Real.log 2 / ((1 / 20) * Real.log x) :=
        div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by positivity) hlogzpBig
      _ = 20 * Real.log 2 / Real.log x := by ring
      _ ≤ δs := h20log
  have hlo : 1005 / 1000 ≤ s'_p := by linarith
  have hlogDP_pos : 0 < Real.log (D / (Pmax : ℝ)) := by
    have := (le_div_iff₀ hlogzpPos).mp hlo
    nlinarith
  have hrpow_eq : (D / (Pmax : ℝ)) ^ (1 / s'_p) = (zp : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have harg : Real.log (D / (Pmax : ℝ)) * (1 / s'_p) = Real.log (zp : ℝ) := by
      dsimp [s'_p]; field_simp [hlogDP_pos.ne', hlogzpPos.ne']
    rw [harg, Real.exp_log (by exact_mod_cast (show 0 < zp by omega))]
  have hzbinLeZp : zbin ≤ zp := by
    dsimp [zbin]; exact hlogz ▸ Nat.pow_log_le_self 2 (by omega)
  have hzbinLeDbox : zbin ≤ Dbox := by
    have hlogLt : Real.log (zp : ℝ) < Real.log (D / (Pmax : ℝ)) := by
      have := (le_div_iff₀ hlogzpPos).mp hlo; nlinarith
    have hzpLt : (zp : ℝ) < D / (Pmax : ℝ) := by
      rw [← Real.exp_log hzpPos, ← Real.exp_log (by positivity : 0 < D / (Pmax : ℝ))]
      exact Real.exp_lt_exp.mpr hlogLt
    have hR : (zbin : ℝ) ≤ (Dbox : ℝ) :=
      ((by exact_mod_cast hzbinLeZp : (zbin : ℝ) ≤ (zp : ℝ)).trans_lt hzpLt).le.trans (Nat.le_ceil _)
    exact_mod_cast hR
  refine ⟨hlo, hsp_le, hdiff_le, hzbinLeDbox, fun z₀ q hq => ?_⟩
  have hqlt : (q : ℝ) < (zbin : ℝ) := by exact_mod_cast (largeOddPrimes_mem hq).2.2.2.2
  have h1 : (zp : ℝ) ≤ (Dbox : ℝ) ^ (1 / s'_p) := by
    rw [← hrpow_eq]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
  exact Nat.lt_ceil.mpr ((hqlt.trans_le (by exact_mod_cast hzbinLeZp)).trans_le h1)

private lemma upper_box_mass_bound {x η ρ₁ δs δu MF s_p s'_p : ℝ} {z₀ U m zp Dbox : ℕ}
    (hxpos : 0 < x) (hlogxpos : 0 < Real.log x) (hη : 0 < η) (hρ₁ : 0 < ρ₁) (hρ₁half : ρ₁ ≤ 1 / 2)
    (hρ₁M : ρ₁ ≤ η / (4 * (MF + η + 1))) (hδu : 0 < δu)
    (hδs_u : δs ≤ δu / 2) (hδs_ρ : δs ≤ ρ₁ / (4 * (1 + ρ₁)))
    (h20log : 20 * Real.log 2 / Real.log x ≤ δs)
    (hMF : suzukiContinuousUpperFactor s_p ≤ MF)
    (hUnif : ∀ a ∈ Set.Icc (1005 / 1000 : ℝ) 5, ∀ b ∈ Set.Icc (1005 / 1000 : ℝ) 5,
      dist a b < δu → dist (suzukiContinuousUpperFactor a) (suzukiContinuousUpperFactor b) < η / 8)
    (hzp2 : 2 ≤ zp) (hlogz : Nat.log 2 zp = m) (hzpX : x ^ ((1 : ℝ) / 20) ≤ (zp : ℝ))
    (hs1 : 101 / 100 ≤ s_p) (hs5 : s_p ≤ 5) (hs'lo : 1005 / 1000 ≤ s'_p) (hs'le : s'_p ≤ s_p)
    (hs'diff : s_p - s'_p ≤ δs)
    (hzbin3 : 3 ≤ 2 ^ m) (hzbinGt : z₀ < 2 ^ m)
    (hMertHi : allPrimesProdLt (2 ^ m) ≤
      (1 + ρ₁ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log ((2 ^ m : ℕ) : ℝ)))
    {sU : ArithmeticFunction ℝ}
    (hsUs : ∀ n, U < n → sU n = 0)
    (hsUmass : natDivMass U sU ≤ natDivDensityProduct (oddPrimesUpTo z₀) * (1 + ρ₁))
    (hsVle : natDivDensityProduct (oddPrimesUpTo z₀) ≤ natDivMass U sU)
    (hRosUp : natDivMass Dbox (rosserArithmeticWeight (largeOddPrimes z₀ (2 ^ m)) Dbox true) ≤
      natDivDensityProduct (largeOddPrimes z₀ (2 ^ m)) * (suzukiContinuousUpperFactor s'_p + η / 8)) :
    natDivMass (2 * (U * Dbox))
      (evenFilter * presievedUpper sU (rosserArithmeticWeight (largeOddPrimes z₀ (2 ^ m)) Dbox true)) ≤
      (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ)) *
        (suzukiContinuousUpperFactor s_p + η) := by
  let Q := largeOddPrimes z₀ (2 ^ m)
  have hQprOdd : ∀ q ∈ Q, q.Prime ∧ Odd q := fun q hq =>
    ⟨(largeOddPrimes_mem hq).1, (largeOddPrimes_mem hq).2.1⟩
  have hrUs : ∀ n, Dbox < n → rosserArithmeticWeight Q Dbox true n = 0 := fun n hn => by
    by_contra hne
    have := (rosserArithmeticWeight_support Q Dbox true hQprOdd hne).2.2.1; omega
  have hMassFactor : natDivMass (2 * (U * Dbox))
      (evenFilter * presievedUpper sU (rosserArithmeticWeight Q Dbox true)) =
      (1 / 2) * (natDivMass U sU * natDivMass Dbox (rosserArithmeticWeight Q Dbox true)) := by
    unfold presievedUpper
    rw [natDivMass_convolution le_rfl evenFilter_support (convolution_support_le le_rfl hsUs hrUs),
      evenFilter_natDivMass le_rfl, natDivMass_convolution le_rfl hsUs hrUs]
  have hV1 : 0 ≤ natDivDensityProduct (oddPrimesUpTo z₀) :=
    natDivDensityProduct_nonneg _ (fun q hq => (Finset.mem_filter.mp hq).2.1.pos)
  have hV2 : 0 ≤ natDivDensityProduct Q :=
    natDivDensityProduct_nonneg _ (fun q hq => (hQprOdd q hq).1.pos)
  have hs'5 : s'_p ≤ 5 := hs'le.trans hs5
  have hF'nn : 0 ≤ suzukiContinuousUpperFactor s'_p + η / 8 :=
    (add_nonneg (suzukiUpperFactor_nonneg (by linarith) hs'5) (by positivity))
  have hU0 : 0 ≤ natDivMass U sU := hV1.trans hsVle
  have hProdUp : natDivMass (2 * (U * Dbox))
      (evenFilter * presievedUpper sU (rosserArithmeticWeight Q Dbox true)) ≤
      allPrimesProdLt (2 ^ m) * ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8)) := by
    rw [hMassFactor, ← allPrimesProdLt_eq_split hzbin3 hzbinGt]
    have h1 := (mul_le_mul_of_nonneg_left hRosUp hU0).trans
      (mul_le_mul_of_nonneg_right hsUmass (mul_nonneg hV2 hF'nn))
    calc
      (1 / 2) * (natDivMass U sU * natDivMass Dbox (rosserArithmeticWeight Q Dbox true))
          ≤ (1 / 2) * ((natDivDensityProduct (oddPrimesUpTo z₀) * (1 + ρ₁)) *
              (natDivDensityProduct Q * (suzukiContinuousUpperFactor s'_p + η / 8))) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q) *
            ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8)) := by ring
  have hlogzpPos : 0 < Real.log (zp : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zp by omega))
  have hlogzbinPos : 0 < Real.log ((2 ^ m : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 ^ m by omega))
  have hlogzpBig : (1 / 20) * Real.log x ≤ Real.log (zp : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hzpX
    rwa [Real.log_rpow hxpos] at h
  have hzpLe2 : (zp : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
    have hlt : zp < 2 ^ (m + 1) := hlogz ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) zp
    have hle : zp ≤ 2 * 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega
    exact_mod_cast hle
  have hlogRel : Real.log (zp : ℝ) - Real.log 2 ≤ Real.log ((2 ^ m : ℕ) : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < zp by omega)) hzpLe2
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith
  have hlogFrac : Real.log 2 / Real.log (zp : ℝ) ≤ δs := by
    calc
      Real.log 2 / Real.log (zp : ℝ) ≤ Real.log 2 / ((1 / 20) * Real.log x) :=
        div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by positivity) hlogzpBig
      _ = 20 * Real.log 2 / Real.log x := by ring
      _ ≤ δs := h20log
  have hMertP : allPrimesProdLt (2 ^ m) ≤
      (1 + ρ₁) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ)) := by
    have hRatio : (1 + ρ₁ / 2) / Real.log ((2 ^ m : ℕ) : ℝ) ≤ (1 + ρ₁) / Real.log (zp : ℝ) := by
      rw [div_le_div_iff₀ hlogzbinPos hlogzpPos]
      have hmul : Real.log 2 ≤ δs * Real.log (zp : ℝ) := (div_le_iff₀ hlogzpPos).mp hlogFrac
      have hmul2 : δs * (4 * (1 + ρ₁)) ≤ ρ₁ := (le_div_iff₀ (by positivity)).mp hδs_ρ
      nlinarith
    calc
      allPrimesProdLt (2 ^ m)
          ≤ Real.exp (-Real.eulerMascheroniConstant) * ((1 + ρ₁ / 2) / Real.log ((2 ^ m : ℕ) : ℝ)) := by
            linarith [show (1 + ρ₁ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log ((2 ^ m : ℕ) : ℝ)) =
              Real.exp (-Real.eulerMascheroniConstant) * ((1 + ρ₁ / 2) / Real.log ((2 ^ m : ℕ) : ℝ)) by ring]
      _ ≤ Real.exp (-Real.eulerMascheroniConstant) * ((1 + ρ₁) / Real.log (zp : ℝ)) :=
        mul_le_mul_of_nonneg_left hRatio (Real.exp_pos _).le
      _ = (1 + ρ₁) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ)) := by ring
  have hFclose : suzukiContinuousUpperFactor s'_p ≤ suzukiContinuousUpperFactor s_p + η / 8 := by
    have hdist : dist s'_p s_p < δu := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'le), neg_sub]
      linarith
    have h1 := hUnif s'_p ⟨hs'lo, hs'5⟩ s_p ⟨by linarith, hs5⟩ hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hFspNN : 0 ≤ suzukiContinuousUpperFactor s_p := suzukiUpperFactor_nonneg (by linarith) hs5
  have hFinalFac : (1 + ρ₁) * ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8)) ≤
      suzukiContinuousUpperFactor s_p + η := by
    have h1 : suzukiContinuousUpperFactor s'_p + η / 8 ≤ suzukiContinuousUpperFactor s_p + η / 4 := by linarith
    have h2 : (1 + ρ₁) * (1 + ρ₁) ≤ 1 + 3 * ρ₁ := by nlinarith
    have h3 : ρ₁ * (MF + η + 1) ≤ η / 4 := by
      have hMF0 : 0 ≤ MF := hFspNN.trans hMF
      have := (le_div_iff₀ (by linarith : 0 < 4 * (MF + η + 1))).mp hρ₁M
      linarith
    nlinarith
  calc
    natDivMass (2 * (U * Dbox))
        (evenFilter * presievedUpper sU (rosserArithmeticWeight Q Dbox true))
        ≤ allPrimesProdLt (2 ^ m) * ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8)) := hProdUp
    _ ≤ ((1 + ρ₁) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ))) *
          ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8)) :=
        mul_le_mul_of_nonneg_right hMertP (mul_nonneg (by positivity) hF'nn)
    _ = (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ)) *
          ((1 + ρ₁) * ((1 + ρ₁) * (suzukiContinuousUpperFactor s'_p + η / 8))) := by ring
    _ ≤ (Real.exp (-Real.eulerMascheroniConstant) / Real.log (zp : ℝ)) *
          (suzukiContinuousUpperFactor s_p + η) :=
        mul_le_mul_of_nonneg_left hFinalFac (div_nonneg (Real.exp_pos _).le hlogzpPos.le)

/-! ### 7. Main Theorem 2: `siftSum_weighted_upper` -/

private lemma siftSum_weighted_upper_unit (hBil : BilinearRemProp)
    (ε η : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) (hη : 0 < η) :
    let r : ℕ := ⌈4 / ε⌉₊ + 4
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x y D : ℝ, X₀ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
        ∀ (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℕ),
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y * x ^ (-2 * ε) ∧ 0 ≤ w p ∧ w p ≤ 1 ∧
            2 ≤ z p ∧ z p ≤ p ∧ x ^ ((1 : ℝ) / 20) ≤ (z p : ℝ) ∧
            101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ∧
            Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ≤ 5) →
          ∑ p ∈ S, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) ≤
            (∑ p ∈ S, w p * (((y / 2) / (p : ℝ)) *
              (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
              (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η))) +
            η * (y / Real.log x) := by
  classical
  intro r
  obtain ⟨MF, _, hMF⟩ := suzukiUpperFactor_bddAbove
  obtain ⟨δu, hδu, hUnif⟩ :=
    Metric.uniformContinuousOn_iff.mp suzukiUpperFactor_uniformContinuousOn (η / 8) (by positivity)
  let ρ₁ : ℝ := min (1 / 2) (η / (4 * (MF + η + 1)))
  have hρ₁ : 0 < ρ₁ := lt_min (by norm_num) (by positivity)
  let e : ℝ := Real.log (1 + ρ₁)
  have he : 0 < e := Real.log_pos (by linarith)
  have hexp_e : Real.exp e = 1 + ρ₁ := Real.exp_log (by linarith)
  obtain ⟨M, hM, hSmall⟩ := exists_natDiv_smallPrime_sieve_weights e he
  let β₀ : ℝ := ε / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  let b : ℝ := β₀ / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let R : ℕ := ⌈1 / b⌉₊
  obtain ⟨δ, Cbil, hδ, hCbil, hBilApp⟩ := hBil ε (R + 3) hε hε'
  obtain ⟨Dup, hDup⟩ := eventually_atTop.mp (natDiv_rosser_upper_density_uniform (η := η / 8) (by positivity))
  obtain ⟨Z₀, _, hMert⟩ := allPrimesProdLt_asymptotic (ρ₁ / 2) (by positivity)
  obtain ⟨Ccost, hCcost, hCostBd⟩ := rosserWholeCost_dyadic R
  obtain ⟨X₁, hX₁, hAB⟩ := level_AB_setup hε hε'
  obtain ⟨X₂, _, hpowβ⟩ := rpow_eventually_ge β₀ 2 hβ₀
  obtain ⟨X₃, _, hpowb⟩ := rpow_eventually_ge b (2 ^ b) hb
  obtain ⟨X₄, _, hpowDup⟩ := rpow_eventually_ge ((2 : ℝ) / 70) (2 * (max 2 Dup : ℝ)) (by norm_num)
  obtain ⟨X₅, _, hpowZ⟩ := rpow_eventually_ge ((1 : ℝ) / 20) (2 * (max 3 Z₀ : ℝ)) (by norm_num)
  obtain ⟨X₆, _, hpowGap⟩ := rpow_eventually_ge ((1 : ℝ) / 20 - β₀) 4 (by
    dsimp [β₀]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : ε / (2 * (M : ℝ)) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith)
  obtain ⟨X₇, _, hpowLev⟩ := rpow_eventually_ge (ε / 2) (16 * (2 : ℝ) ^ (R + 2)) (by positivity)
  obtain ⟨X₈, _, hpowA⟩ := rpow_eventually_ge (ε / 2) 8 (by positivity)
  let δs : ℝ := min (min (5 / 1000) (δu / 2)) (ρ₁ / (4 * (1 + ρ₁)))
  have hδs : 0 < δs := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  let X₉ : ℝ := max 16 (Real.exp (20 * Real.log 2 / δs))
  let Ctot : ℝ := Cbil * (16 * (Ccost * 4 ^ ((R + 1) ^ 2)))
  have hCtot : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  obtain ⟨X₁₀, _, hRemAbs⟩ := log_pow_mul_rpow_neg_eventually Ctot δ η hCtot hδ hη ((R + 1) ^ 2 + 3)
  let X₀ : ℝ := max (max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ X₆) (max X₇ X₈))) (max X₉ X₁₀)
  have hX₀16 : 16 ≤ X₀ :=
    hX₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨X₀, hX₀16, fun x y D hx hy1 hy2 hD S w z hS => ?_⟩
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx3 : X₃ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx4 : X₄ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx5 : X₅ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx6 : X₆ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx7 : X₇ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx8 : X₈ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx9 : X₉ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx10 : X₁₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx16 : 16 ≤ x := hX₀16.trans hx
  have hxpos : 0 < x := by linarith
  have hx1R : 1 ≤ x := by linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hypos : 0 < y := (Real.rpow_pos_of_pos hxpos _).trans_le hy1
  have h20log : 20 * Real.log 2 / Real.log x ≤ δs := by
    have h := Real.log_le_log (Real.exp_pos _) ((le_max_right 16 _).trans hx9)
    rw [Real.log_exp] at h
    rw [div_le_iff₀ hlogxpos]
    have := (div_le_iff₀ hδs).mp h
    linarith
  obtain ⟨hA2, hB2, hAle, hBle, hAhalf, hABle, hDloX, hDhiX⟩ := hAB x y D hx1 hy1 hy2 hD
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos _).trans_le hDloX
  set A := ⌊y * x ^ (-ε)⌋₊
  set B := ⌊y * x ^ (-(5 : ℝ) / 14 - ε)⌋₊
  set K := Nat.log 2 ⌊x⌋₊ + 1
  have hK := dyadic_top_bounds hx16
  set z₀ := ⌊x ^ β₀⌋₊
  set U := z₀ ^ M
  have hz₀2 : 2 ≤ z₀ := Nat.le_floor (by norm_num; exact hpowβ x hx2)
  have hUle : (U : ℝ) ≤ x ^ (ε / 2) := by
    dsimp [U, z₀]; rw [Nat.cast_pow]
    calc
      (⌊x ^ β₀⌋₊ : ℝ) ^ M ≤ (x ^ β₀) ^ M :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) M
      _ = x ^ (β₀ * (M : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      _ = x ^ (ε / 2) := by congr 1; dsimp [β₀]; field_simp [hMpos.ne']
  obtain ⟨_, sU, hsSupp, hsAbs, _, hsUp, hsPt, _, hsUmass0, hsVle, _⟩ := hSmall z₀ U hz₀2 le_rfl
  have hsUmass : natDivMass U sU ≤ natDivDensityProduct (oddPrimesUpTo z₀) * (1 + ρ₁) := by
    rwa [hexp_e] at hsUmass0
  have hsUs : ∀ n, U < n → sU n = 0 := fun n hn => (hsSupp n (fun h => by omega)).2
  have hfnn : ∀ t, 0 ≤ fWeight r x y t := (fWeight_props (by dsimp [r]; omega) hypos).1
  let box : ℕ × ℕ → Finset ℕ := fun jm =>
    S.filter (fun p => Nat.log 2 p = jm.1 ∧ Nat.log 2 (z p) = jm.2)
  let Active : Finset (ℕ × ℕ) :=
    (Finset.range K ×ˢ Finset.range K).filter (fun jm => (box jm).Nonempty)
  have hmaps : ∀ p ∈ S, (Nat.log 2 p, Nat.log 2 (z p)) ∈ Active := by
    intro p hp
    have hsp := hS p hp
    have hpx : (p : ℝ) ≤ x := by
      have h1 : x ^ (-2 * ε) ≤ 1 := by
        calc x ^ (-2 * ε) ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1R (by linarith)
          _ = 1 := Real.rpow_zero x
      exact hsp.2.1.trans ((mul_le_of_le_one_right hypos.le h1).trans
        (hy2.trans (Real.rpow_le_self_of_one_le hx1R (by norm_num))))
    have hpfl : p ≤ ⌊x⌋₊ := Nat.le_floor hpx
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hpfl)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (hsp.2.2.2.2.2.1.trans hpfl)))⟩,
      ⟨p, Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩⟩⟩
  let Pmax : ℕ × ℕ → ℕ := fun jm => 2 ^ (jm.1 + 1)
  let zbin : ℕ × ℕ → ℕ := fun jm => 2 ^ jm.2
  let Dbox : ℕ × ℕ → ℕ := fun jm => ⌈D / (Pmax jm : ℝ)⌉₊
  let Qbox : ℕ × ℕ → Finset ℕ := fun jm => largeOddPrimes z₀ (zbin jm)
  let uW : ℕ × ℕ → ArithmeticFunction ℝ := fun jm =>
    evenFilter * presievedUpper sU (rosserArithmeticWeight (Qbox jm) (Dbox jm) true)
  let boxCoeff : ℕ × ℕ → ArithmeticFunction ℝ := fun jm => markBox (box jm) w * uW jm
  have hboxProp : ∀ jm ∈ Active,
      RealBilinearExpansion (Finset.Ioc 0 (A * B)) (↑(boxCoeff jm) : ℕ → ℝ) A B (R + 3)
        (∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) ∧
      ∑ p ∈ box jm, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) ≤
        (∑ p ∈ box jm, w p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η))) +
        ∑ n ∈ Finset.Ioc 0 (A * B), boxCoeff jm n * remA (fWeight r x y) ⌊x⌋₊ n (y / 2) := by
    intro jm hjm
    obtain ⟨p₀, hp₀box⟩ := (Finset.mem_filter.mp hjm).2
    obtain ⟨hp₀S, hlogp₀, hlogz₀⟩ := Finset.mem_filter.mp hp₀box
    have hsp₀ := hS p₀ hp₀S
    have hPmaxLe : (Pmax jm : ℝ) ≤ 2 * y * x ^ (-2 * ε) := by
      have h1 : 2 ^ jm.1 ≤ p₀ := hlogp₀ ▸ Nat.pow_log_le_self 2 hsp₀.1.ne_zero
      have h2 : Pmax jm = 2 * 2 ^ jm.1 := by dsimp [Pmax]; rw [pow_succ, mul_comm]
      have h3 : (Pmax jm : ℝ) ≤ 2 * (p₀ : ℝ) := by exact_mod_cast (h2 ▸ Nat.mul_le_mul_left 2 h1)
      linarith [hsp₀.2.1]
    have hPmaxPos : (0 : ℝ) < (Pmax jm : ℝ) := by dsimp [Pmax]; positivity
    have hDdivLo : (max 2 Dup : ℝ) ≤ D / (Pmax jm : ℝ) := by
      have h2 : (1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε)) ≤ D / (Pmax jm : ℝ) := by
        rw [hD, le_div_iff₀ hPmaxPos]
        have hxpow : x ^ (-(5 : ℝ) / 14 - ε) * x ^ (-2 * ε) = x ^ (-(5 : ℝ) / 14 - 3 * ε) := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        calc
          (1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε)) * (Pmax jm : ℝ)
              ≤ (1 / 2) * (y * x ^ (-(5 : ℝ) / 14 - ε)) * (2 * y * x ^ (-2 * ε)) :=
            mul_le_mul_of_nonneg_left hPmaxLe (by positivity)
          _ = y ^ 2 * (x ^ (-(5 : ℝ) / 14 - ε) * x ^ (-2 * ε)) := by ring
          _ = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) := by rw [hxpow]
      have h3 : x ^ ((2 : ℝ) / 70) ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := by
        calc
          x ^ ((2 : ℝ) / 70) ≤ x ^ ((2 : ℝ) / 5 + (-(5 : ℝ) / 14 - ε)) :=
            Real.rpow_le_rpow_of_exponent_le hx1R (by linarith)
          _ = x ^ ((2 : ℝ) / 5) * x ^ (-(5 : ℝ) / 14 - ε) := Real.rpow_add hxpos _ _
          _ ≤ y * x ^ (-(5 : ℝ) / 14 - ε) := mul_le_mul_of_nonneg_right hy1 (by positivity)
      linarith [hpowDup x hx4]
    have hDboxGe : max 2 Dup ≤ Dbox jm := by
      have h1 : ((max 2 Dup : ℕ) : ℝ) ≤ (Dbox jm : ℝ) := by
        calc
          ((max 2 Dup : ℕ) : ℝ) = max (2 : ℝ) (Dup : ℝ) := by push_cast; rfl
          _ ≤ D / (Pmax jm : ℝ) := hDdivLo
          _ ≤ (Dbox jm : ℝ) := Nat.le_ceil _
      exact_mod_cast h1
    have hDbox2 : 2 ≤ Dbox jm := (le_max_left 2 Dup).trans hDboxGe
    have hDboxDup : Dup ≤ Dbox jm := (le_max_right 2 Dup).trans hDboxGe
    have hDboxLe : (Dbox jm : ℝ) ≤ 2 * (D / (Pmax jm : ℝ)) := by
      have h1 : (2 : ℝ) ≤ D / (Pmax jm : ℝ) := (le_max_left (2 : ℝ) (Dup : ℝ)).trans hDdivLo
      have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ D / (Pmax jm : ℝ))
      change (Dbox jm : ℝ) < D / (Pmax jm : ℝ) + 1 at h2
      linarith
    have hDboxK : Dbox jm ≤ 2 ^ K := by
      have hPge1 : (1 : ℝ) ≤ (Pmax jm : ℝ) := by
        dsimp [Pmax]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
      have hdivle : D / (Pmax jm : ℝ) ≤ x := (div_le_self hDpos.le hPge1).trans hDhiX
      have h1 : Dbox jm ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact hdivle.trans (Nat.lt_floor_add_one x).le)
      exact h1.trans hK.1
    have hzbinLo : (1 / 2) * x ^ ((1 : ℝ) / 20) ≤ (zbin jm : ℝ) := by
      have hlt : z p₀ < 2 ^ (jm.2 + 1) := hlogz₀ ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (z p₀)
      have hle : z p₀ ≤ 2 * zbin jm := by
        have : 2 ^ (jm.2 + 1) = 2 * zbin jm := by dsimp [zbin]; rw [pow_succ, mul_comm]
        omega
      have h1 : (z p₀ : ℝ) ≤ 2 * (zbin jm : ℝ) := by exact_mod_cast hle
      linarith [hsp₀.2.2.2.2.2.2.1]
    have hzbinZ : max 3 Z₀ ≤ zbin jm := by
      have h1 : ((max 3 Z₀ : ℕ) : ℝ) ≤ (zbin jm : ℝ) := by
        calc
          ((max 3 Z₀ : ℕ) : ℝ) = max (3 : ℝ) (Z₀ : ℝ) := by push_cast; rfl
          _ ≤ (1 / 2) * x ^ ((1 : ℝ) / 20) := by linarith [hpowZ x hx5]
          _ ≤ (zbin jm : ℝ) := hzbinLo
      exact_mod_cast h1
    have hzbin3 : 3 ≤ zbin jm := (le_max_left 3 Z₀).trans hzbinZ
    have hzbinZ₀ : Z₀ ≤ zbin jm := (le_max_right 3 Z₀).trans hzbinZ
    have hzbinGt : z₀ < zbin jm := by
      have h1 : (z₀ : ℝ) < (zbin jm : ℝ) := by
        calc
          (z₀ : ℝ) ≤ x ^ β₀ := Nat.floor_le (by positivity)
          _ < 2 * x ^ β₀ := by linarith [Real.rpow_pos_of_pos hxpos β₀]
          _ ≤ (1 / 2) * (x ^ ((1 : ℝ) / 20 - β₀) * x ^ β₀) := by
            have := mul_le_mul_of_nonneg_right (hpowGap x hx6) (Real.rpow_pos_of_pos hxpos β₀).le
            linarith
          _ = (1 / 2) * x ^ ((1 : ℝ) / 20) := by rw [← Real.rpow_add hxpos, sub_add_cancel]
          _ ≤ (zbin jm : ℝ) := hzbinLo
      exact_mod_cast h1
    have hSeedA : Pmax jm * (2 * U) ≤ A := by
      have h1 : ((Pmax jm * (2 * U) : ℕ) : ℝ) ≤ (A : ℝ) := by
        have h8 := hpowA x hx8
        calc
          ((Pmax jm * (2 * U) : ℕ) : ℝ) = (Pmax jm : ℝ) * (2 * (U : ℝ)) := by push_cast; ring
          _ ≤ (2 * y * x ^ (-2 * ε)) * (2 * x ^ (ε / 2)) :=
            mul_le_mul hPmaxLe (by linarith) (by positivity) (by positivity)
          _ = 4 * y * (x ^ (-2 * ε) * x ^ (ε / 2)) := by ring
          _ = 4 * y * x ^ (-ε) * x ^ (-(ε / 2)) := by
            have hxpow : x ^ (-2 * ε) * x ^ (ε / 2) = x ^ (-ε) * x ^ (-(ε / 2)) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
            rw [hxpow]; ring
          _ ≤ (1 / 2) * (y * x ^ (-ε)) := by
            rw [Real.rpow_neg hxpos.le (ε / 2)]
            have hinv : (x ^ (ε / 2))⁻¹ ≤ (1 : ℝ) / 8 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) h8
            have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 4 * y * x ^ (-ε) by positivity)
            linarith
          _ ≤ (A : ℝ) := hAhalf
      exact_mod_cast h1
    have hLevelBox : (Pmax jm * (2 * U)) * (2 ^ (R + 2) * Dbox jm) ≤ A * B := by
      have h1 : (((Pmax jm * (2 * U)) * (2 ^ (R + 2) * Dbox jm) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
        calc
          (((Pmax jm * (2 * U)) * (2 ^ (R + 2) * Dbox jm) : ℕ) : ℝ)
              = (Pmax jm : ℝ) * (2 * (U : ℝ)) * ((2 : ℝ) ^ (R + 2) * (Dbox jm : ℝ)) := by push_cast; ring
          _ ≤ (Pmax jm : ℝ) * (2 * x ^ (ε / 2)) * ((2 : ℝ) ^ (R + 2) * (2 * (D / (Pmax jm : ℝ)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hPmaxPos.le)
                (mul_le_mul_of_nonneg_left hDboxLe (by positivity)) (by positivity) (by positivity)
          _ = (1 / 4) * D * ((16 * (2 : ℝ) ^ (R + 2)) * x ^ (ε / 2)) := by
              field_simp [hPmaxPos.ne']; ring
          _ ≤ (1 / 4) * D * (x ^ (ε / 2) * x ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpowLev x hx7) (by positivity)) (by positivity)
          _ = (1 / 4) * D * x ^ ε := by rw [← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ ((A * B : ℕ) : ℝ) := hABle
      exact_mod_cast h1
    have hQrange : ∀ q ∈ Qbox jm, q.Prime ∧ (((2 ^ K : ℕ) : ℝ) ^ b) ≤ (q : ℝ) ∧ q ≤ 2 ^ K := by
      intro q hq
      have hm := largeOddPrimes_mem hq
      have hzbinLeP0 : zbin jm ≤ p₀ := by
        have hzle : zbin jm ≤ z p₀ := by
          dsimp [zbin]; exact hlogz₀ ▸ Nat.pow_log_le_self 2 (by have := hsp₀.2.2.2.2.1; omega)
        exact hzle.trans hsp₀.2.2.2.2.2.1
      have hp0K : p₀ ≤ 2 ^ K := by
        have h1 : (p₀ : ℝ) ≤ x := by
          have hneg : x ^ (-2 * ε) ≤ 1 := by
            calc x ^ (-2 * ε) ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1R (by linarith)
              _ = 1 := Real.rpow_zero x
          exact hsp₀.2.1.trans ((mul_le_of_le_one_right hypos.le hneg).trans
            (hy2.trans (Real.rpow_le_self_of_one_le hx1R (by norm_num))))
        exact (Nat.le_floor h1).trans hK.1.le
      refine ⟨hm.1, ?_, (hm.2.2.2.2.le.trans hzbinLeP0).trans hp0K⟩
      have h2K : ((2 ^ K : ℕ) : ℝ) ^ b ≤ x ^ β₀ := by
        calc
          ((2 ^ K : ℕ) : ℝ) ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by positivity) hK.2.1 hb.le
          _ = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hxpos.le
          _ ≤ x ^ b * x ^ b := mul_le_mul_of_nonneg_right (hpowb x hx3) (by positivity)
          _ = x ^ β₀ := by rw [← Real.rpow_add hxpos]; congr 1; dsimp [b]; ring
      have hlt : x ^ β₀ < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : ((z₀ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show z₀ + 1 ≤ q by omega)
      push_cast at hle
      exact h2K.trans (hlt.le.trans hle)
    have hboxInfo : ∀ p ∈ box jm,
        1 ≤ p ∧ p ≤ Pmax jm ∧ Nat.Coprime p (primorial (zbin jm)) ∧ 0 ≤ w p ∧ w p ≤ 1 := by
      intro p hp
      obtain ⟨hpS, hlogp, hlogz⟩ := Finset.mem_filter.mp hp
      have hsp := hS p hpS
      have hple : p ≤ Pmax jm := by
        dsimp [Pmax]
        exact (hlogp ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
      have hzle : zbin jm ≤ z p := by
        dsimp [zbin]; exact hlogz ▸ Nat.pow_log_le_self 2 (by have := hsp.2.2.2.2.1; omega)
      have hcop : Nat.Coprime p (primorial (zbin jm)) := by
        rw [coprime_primorial_iff]
        intro q hq hqp
        have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hsp.1).mp hqp
        rw [heq]; exact hzle.trans hsp.2.2.2.2.2.1
      exact ⟨hsp.1.pos, hple, hcop, hsp.2.2.1, hsp.2.2.2.1⟩
    have hExp := box_evenFilter_presievedUpper_real_expansion hb hDbox2 hDboxK le_rfl
      (Qbox jm) hQrange hLevelBox (box jm) (fun p hp => (hboxInfo p hp).2.1) w
      (fun p hp => ⟨(hboxInfo p hp).2.2.2.1, (hboxInfo p hp).2.2.2.2⟩)
      sU (Finset.Ioc 0 (A * B)) hSeedA (by omega : 1 ≤ B) hsUs (fun n => (hsAbs n).2)
    refine ⟨hExp, ?_⟩
    have hδs5 : δs ≤ 5 / 1000 := (min_le_left _ _).trans (min_le_left _ _)
    have hs0 := upper_box_s_bounds hxpos hlogxpos hDpos hδs5 h20log hsp₀.1 hlogp₀ hlogz₀
      hsp₀.2.2.2.2.1 hsp₀.2.2.2.2.2.2.1 hsp₀.2.2.2.2.2.2.2.1
    have huPt := presievedUpper_full_pointwise hzbin3 hzbinGt hDbox2 hs0.2.2.2.1 hsUp
      (fun m hm => (hsPt m hm).2)
    have hQprOdd : ∀ q ∈ Qbox jm, q.Prime ∧ Odd q := fun q hq =>
      ⟨(largeOddPrimes_mem hq).1, (largeOddPrimes_mem hq).2.1⟩
    have hQpr2 : ∀ q ∈ Qbox jm, q.Prime ∧ 2 < q := fun q hq =>
      ⟨(largeOddPrimes_mem hq).1, (largeOddPrimes_mem hq).2.2.1⟩
    have hrUs : ∀ n, Dbox jm < n → rosserArithmeticWeight (Qbox jm) (Dbox jm) true n = 0 :=
      fun n hn => by
        by_contra hne
        have := (rosserArithmeticWeight_support (Qbox jm) (Dbox jm) true hQprOdd hne).2.2.1; omega
    have huSupp : ∀ n, 2 * (U * Dbox jm) < n → uW jm n = 0 :=
      convolution_support_le le_rfl evenFilter_support (convolution_support_le le_rfl hsUs hrUs)
    have hPM : Pmax jm * (2 * (U * Dbox jm)) ≤ A * B := by
      have hpow1 : 1 ≤ 2 ^ (R + 2) := Nat.one_le_pow _ _ (by norm_num)
      calc
        Pmax jm * (2 * (U * Dbox jm)) = (Pmax jm * (2 * U)) * (1 * Dbox jm) := by ring
        _ ≤ (Pmax jm * (2 * U)) * (2 ^ (R + 2) * Dbox jm) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow1)
        _ ≤ A * B := hLevelBox
    have hMono : ∑ p ∈ box jm, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) ≤
        ∑ p ∈ box jm, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (zbin jm) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpS, _, hlogz⟩ := Finset.mem_filter.mp hp
      have hsp := hS p hpS
      have hzle : zbin jm ≤ z p := by
        dsimp [zbin]; exact hlogz ▸ Nat.pow_log_le_self 2 (by have := hsp.2.2.2.2.1; omega)
      exact mul_le_mul_of_nonneg_left (siftSum_mono_z hfnn ⌊x⌋₊ p hzle) hsp.2.2.1
    have hBoxUp := siftSum_box_upper_of_weight hfnn ⌊x⌋₊ (Pmax jm) (2 * (U * Dbox jm))
      (A * B) (zbin jm) (y / 2) hPM (box jm) w hboxInfo (uW jm) huSupp huPt.1 huPt.2
    have hMainBox : (y / 2) * ((∑ p ∈ box jm, w p / (p : ℝ)) * natDivMass (2 * (U * Dbox jm)) (uW jm)) ≤
        ∑ p ∈ box jm, w p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpS, hlogp, hlogz⟩ := Finset.mem_filter.mp hp
      have hsp := hS p hpS
      have hsb := upper_box_s_bounds hxpos hlogxpos hDpos hδs5 h20log hsp.1 hlogp hlogz
        hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1
      have hRosUp := hDup (Dbox jm) hDboxDup _ (by linarith [hsb.1])
        (hsb.2.1.trans hsp.2.2.2.2.2.2.2.2) (Qbox jm) hQpr2 (hsb.2.2.2.2 z₀)
      have hMB := upper_box_mass_bound hxpos hlogxpos hη hρ₁ (min_le_left _ _) (min_le_right _ _) hδu
        ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) h20log
        (hMF _ ⟨by linarith [hsp.2.2.2.2.2.2.2.1], hsp.2.2.2.2.2.2.2.2⟩) hUnif
        hsp.2.2.2.2.1 hlogz hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2
        hsb.1 hsb.2.1 hsb.2.2.1 hzbin3 hzbinGt (hMert (zbin jm) hzbinZ₀).2
        hsUs hsUmass hsVle hRosUp
      have hwp := hsp.2.2.1
      have h1 : (y / 2) * (w p / (p : ℝ) * natDivMass (2 * (U * Dbox jm)) (uW jm)) =
          w p * ((y / 2) / (p : ℝ)) * natDivMass (2 * (U * Dbox jm)) (uW jm) := by ring
      rw [h1, show w p * (((y / 2) / (p : ℝ)) *
            (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
            (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) =
          w p * ((y / 2) / (p : ℝ)) *
            ((Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
            (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) by ring]
      exact mul_le_mul_of_nonneg_left hMB (by positivity)
    exact hMono.trans (hBoxUp.trans (add_le_add hMainBox le_rfl))
  have hPartLhs : ∑ p ∈ S, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) =
      ∑ jm ∈ Active, ∑ p ∈ box jm, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun jm _ => Finset.sum_congr (by ext p; simp [box, Prod.ext_iff]) (fun _ _ => rfl)
  have hPartRhs :
      ∑ p ∈ S, w p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) =
      ∑ jm ∈ Active, ∑ p ∈ box jm, w p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun jm _ => Finset.sum_congr (by ext p; simp [box, Prod.ext_iff]) (fun _ _ => rfl)
  rw [hPartLhs, hPartRhs]
  have hSumBox : ∑ jm ∈ Active, ∑ p ∈ box jm, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) ≤
      (∑ jm ∈ Active, ∑ p ∈ box jm, w p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η))) +
      ∑ n ∈ Finset.Ioc 0 (A * B), (∑ jm ∈ Active, boxCoeff jm n) *
        remA (fWeight r x y) ⌊x⌋₊ n (y / 2) := by
    have h1 := Finset.sum_le_sum fun jm hjm => (hboxProp jm hjm).2
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
  refine hSumBox.trans (add_le_add le_rfl ?_)
  have hCombExp := realBilinearExpansion_sum
    (c := fun (jm : Active) n => boxCoeff jm.1 n)
    (cost := fun _ => ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val)
    (fun jm => (hboxProp jm.1 jm.2).1)
  have hSumEq : ∀ n ∈ Finset.Ioc 0 (A * B),
      (∑ jm ∈ Active, boxCoeff jm n) = ∑ jm : Active, boxCoeff jm.1 n := fun n _ =>
    (Finset.sum_coe_sort Active (fun jm => boxCoeff jm n)).symm
  have hTotCostEq : (∑ _ : Active, ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) =
      (Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  have hTotCostNN : 0 ≤ ∑ _ : Active, ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun r' _ => rosserExpansionCost_nonneg _ _
  have hRem := hBilApp x y A B (fun n => ∑ jm ∈ Active, boxCoeff jm n) _
    hx16 hy1 hy2 (by omega) (by omega) hAle hBle hTotCostNN (hCombExp.congr hSumEq)
  have hActCard : (Active.card : ℝ) ≤ 16 * (Real.log x) ^ 2 := by
    have hcard : Active.card ≤ K * K := by
      calc Active.card ≤ (Finset.range K ×ˢ Finset.range K).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = K * K := by rw [Finset.card_product, Finset.card_range]
    calc
      (Active.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (K : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (1 + (K : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) (by linarith) 2
      _ ≤ (4 * Real.log x) ^ 2 := pow_le_pow_left₀ (by positivity) hK.2.2 2
      _ = 16 * (Real.log x) ^ 2 := by ring
  have hCostLe := sum_rosserExpansionCost_le hCostBd hCcost hx16
  have hRemLe : Cbil * (∑ _ : Active, ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) *
      y * x ^ (-δ) ≤ η * (y / Real.log x) := by
    rw [hTotCostEq]
    have h1 : (Active.card : ℝ) * (∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) ≤
        (16 * (Ccost * 4 ^ ((R + 1) ^ 2))) * (Real.log x) ^ ((R + 1) ^ 2 + 2) := by
      have hmul := mul_le_mul hActCard hCostLe
        (Finset.sum_nonneg fun r' _ => rosserExpansionCost_nonneg _ _) (by positivity)
      calc
        (Active.card : ℝ) * (∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val)
            ≤ (16 * (Real.log x) ^ 2) * ((Ccost * 4 ^ ((R + 1) ^ 2)) * (Real.log x) ^ ((R + 1) ^ 2)) := hmul
        _ = (16 * (Ccost * 4 ^ ((R + 1) ^ 2))) * ((Real.log x) ^ ((R + 1) ^ 2) * (Real.log x) ^ 2) := by ring
        _ = (16 * (Ccost * 4 ^ ((R + 1) ^ 2))) * (Real.log x) ^ ((R + 1) ^ 2 + 2) := by rw [← pow_add]
    have h2 : Cbil * ((Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) *
        x ^ (-δ) ≤ η / Real.log x := by
      rw [le_div_iff₀ hlogxpos]
      have hmul := mul_le_mul_of_nonneg_left h1 hCbil.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (mul_nonneg (Real.rpow_nonneg hxpos.le (-δ)) hlogxpos.le)
      calc
        Cbil * ((Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) *
            x ^ (-δ) * Real.log x
            = (Cbil * ((Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val)) *
                (x ^ (-δ) * Real.log x) := by ring
        _ ≤ (Cbil * ((16 * (Ccost * 4 ^ ((R + 1) ^ 2))) * (Real.log x) ^ ((R + 1) ^ 2 + 2))) *
                (x ^ (-δ) * Real.log x) := hmul2
        _ = Ctot * ((Real.log x) ^ ((R + 1) ^ 2 + 2) * Real.log x) * x ^ (-δ) := by dsimp [Ctot]; ring
        _ = Ctot * (Real.log x) ^ ((R + 1) ^ 2 + 3) * x ^ (-δ) := by rw [← pow_succ]
        _ ≤ η := hRemAbs x hx10
    calc
      Cbil * ((Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) * y * x ^ (-δ)
          = (Cbil * ((Active.card : ℝ) * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) *
              x ^ (-δ)) * y := by ring
      _ ≤ (η / Real.log x) * y := mul_le_mul_of_nonneg_right h2 hypos.le
      _ = η * (y / Real.log x) := by ring
  exact (le_abs_self _).trans (hRem.trans hRemLe)

theorem siftSum_weighted_upper (hBil : BilinearRemProp)
    (ε η : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) (hη : 0 < η) :
    let r : ℕ := ⌈4 / ε⌉₊ + 4
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x y D : ℝ, X₀ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
        ∀ (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℕ) (W : ℝ), 0 < W →
          (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y * x ^ (-2 * ε) ∧ 0 ≤ w p ∧ w p ≤ W ∧
            2 ≤ z p ∧ z p ≤ p ∧ x ^ ((1 : ℝ) / 20) ≤ (z p : ℝ) ∧
            101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ∧
            Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ≤ 5) →
          ∑ p ∈ S, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) ≤
            (∑ p ∈ S, w p * (((y / 2) / (p : ℝ)) *
              (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
              (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η))) +
            η * W * (y / Real.log x) := by
  intro r
  obtain ⟨X₀, hX₀, hUnit⟩ := siftSum_weighted_upper_unit hBil ε η hε hε' hη
  refine ⟨X₀, hX₀, fun x y D hx hy1 hy2 hD S w z W hW hS => ?_⟩
  let w' : ℕ → ℝ := fun p => w p / W
  have hS' : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y * x ^ (-2 * ε) ∧ 0 ≤ w' p ∧ w' p ≤ 1 ∧
      2 ≤ z p ∧ z p ≤ p ∧ x ^ ((1 : ℝ) / 20) ≤ (z p : ℝ) ∧
      101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ∧
      Real.log (D / (p : ℝ)) / Real.log (z p : ℝ) ≤ 5 := by
    intro p hp
    have hsp := hS p hp
    exact ⟨hsp.1, hsp.2.1, div_nonneg hsp.2.2.1 hW.le, (div_le_one hW).mpr hsp.2.2.2.1,
      hsp.2.2.2.2⟩
  have h := mul_le_mul_of_nonneg_left (hUnit x y D hx hy1 hy2 hD S w' z hS') hW.le
  rw [Finset.mul_sum, mul_add, Finset.mul_sum] at h
  have hlhs : ∑ p ∈ S, W * (w' p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p)) =
      ∑ p ∈ S, w p * siftSum (fWeight r x y) ⌊x⌋₊ p (z p) :=
    Finset.sum_congr rfl fun p _ => by dsimp [w']; rw [← mul_assoc, mul_div_cancel₀ _ hW.ne']
  have hrhs : ∑ p ∈ S, W * (w' p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η))) =
      ∑ p ∈ S, w p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (z p : ℝ)) + η)) :=
    Finset.sum_congr rfl fun p _ => by dsimp [w']; rw [← mul_assoc, mul_div_cancel₀ _ hW.ne']
  rw [hlhs, hrhs] at h
  linarith

end

end IwaniecLaborde
