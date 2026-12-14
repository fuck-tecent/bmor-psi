import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveSmall
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost

/- SPDX-License-Identifier: Apache-2.0
Sieve estimates adapted from zhilizeng6648, Goldbach-Proofs ed3d2a671,
IwaniecLaborde1981P2ShortIntervals9over20/LinearSieveBridge.lean.
The square gap permits the lower parameter 5/2 and upper parameter 2. -/

open Finset Filter BigOperators
open Dyadic2k.RI IwaniecLaborde

namespace Conjectures.Goldbach.OaildLegRough_aux
noncomputable section
def StripBilinear : Prop :=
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



lemma rpow_eventually_ge (α B : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → B ≤ x ^ α := by
  let X₀ : ℝ := max 16 ((max 1 B) ^ (1 / α))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : (max 1 B) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
  have hpow := Real.rpow_le_rpow (by positivity) hx1 hα.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact (le_max_right 1 B).trans hpow

lemma log_pow_mul_rpow_neg_eventually (C δ ρ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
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

lemma dyadic_top_bounds {x : ℝ} (hx : 16 ≤ x) :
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

lemma rosserExpansionCost_nonneg (N r : ℕ) : 0 ≤ rosserExpansionCost N r := by
  unfold rosserExpansionCost
  have hlog : 0 ≤ Real.log (rosserGridModulus N r : ℝ) := Real.log_natCast_nonneg _
  positivity

lemma sum_rosserExpansionCost_le {R : ℕ} {Ccost : ℝ}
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

lemma level_AB_setup {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 100) :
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



lemma hasPrimeSupport_mul {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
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

lemma hasPrimeSupport_add {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) :
    HasPrimeSupport P (f + g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by rw [add_apply, h, hgn, add_zero])
  · exact hf n h hp

lemma hasPrimeSupport_sub_local {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) :
    HasPrimeSupport P (f - g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by rw [sub_apply, h, hgn, sub_zero])
  · exact hf n h hp

lemma sieveSetIndicator_union_local (P Q : Finset ℕ) (m : ℕ) :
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

lemma sieveSetIndicator_nonneg_local (P : Finset ℕ) (m : ℕ) :
    0 ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator; split_ifs <;> norm_num

lemma presievedLower_full_pointwise {z₀ z D : ℕ} (hz : 3 ≤ z) (hzz : z₀ < z)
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
      if Nat.Coprime m (IwaniecLaborde.primorial z) then 1 else 0 := by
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

end
end Conjectures.Goldbach.OaildLegRough_aux
