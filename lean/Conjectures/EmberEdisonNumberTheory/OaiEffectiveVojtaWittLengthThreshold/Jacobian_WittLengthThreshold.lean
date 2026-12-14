import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_LongJets
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Harmonic.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

private lemma self_le_pow_of_one_le {base : ℝ} (hbase : 1 ≤ base)
    {exponent : ℕ} (hexponent : 1 ≤ exponent) : base ≤ base ^ exponent := by
  simpa only [pow_one] using pow_le_pow_right₀ hbase hexponent

private lemma combinatorial_le_exp {count : ℕ} {threshold : ℝ}
    (hthreshold : 10 ≤ threshold) (hcount : (count : ℝ) ≤ threshold) :
    (((count + 1) ^ (2 * count + 1) * count ^ 2 : ℕ) : ℝ) ≤
      Real.exp (threshold ^ 8) := by
  push_cast
  have hthreshold0 : 0 ≤ threshold := by linarith
  have hbase : (count : ℝ) + 1 ≤ Real.exp threshold := by
    calc
      (count : ℝ) + 1 ≤ threshold + 1 := by linarith
      _ ≤ Real.exp threshold := Real.add_one_le_exp threshold
  have hthreshold_exp : threshold ≤ Real.exp threshold := by
    linarith [Real.add_one_le_exp threshold]
  have hcount_exp : (count : ℝ) ≤ Real.exp threshold := hcount.trans hthreshold_exp
  have hbase_pow :
      ((count : ℝ) + 1) ^ (2 * count + 1) ≤
        (Real.exp threshold) ^ (2 * count + 1) :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hsquare : (count : ℝ) ^ 2 ≤ (Real.exp threshold) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg count) hcount_exp 2
  have hproduct :
      ((count : ℝ) + 1) ^ (2 * count + 1) * (count : ℝ) ^ 2 ≤
        (Real.exp threshold) ^ (2 * count + 1) * (Real.exp threshold) ^ 2 :=
    mul_le_mul hbase_pow hsquare (by positivity) (by positivity)
  have hcoefficient : 2 * (count : ℝ) + 3 ≤ 3 * threshold := by linarith
  have hquadratic : 3 * threshold * threshold ≤ threshold ^ 3 := by
    calc
      3 * threshold * threshold = 3 * threshold ^ 2 := by ring
      _ ≤ threshold * threshold ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith : 3 ≤ threshold)
          (pow_nonneg hthreshold0 2)
      _ = threshold ^ 3 := by ring
  have hpower : threshold ^ 3 ≤ threshold ^ 8 :=
    pow_le_pow_right₀ (by linarith : 1 ≤ threshold) (by decide)
  have hexponent : (2 * (count : ℝ) + 3) * threshold ≤ threshold ^ 8 := by
    calc
      (2 * (count : ℝ) + 3) * threshold ≤ (3 * threshold) * threshold :=
        mul_le_mul_of_nonneg_right hcoefficient hthreshold0
      _ = 3 * threshold * threshold := by ring
      _ ≤ threshold ^ 3 := hquadratic
      _ ≤ threshold ^ 8 := hpower
  calc
    ((count : ℝ) + 1) ^ (2 * count + 1) * (count : ℝ) ^ 2 ≤
        (Real.exp threshold) ^ (2 * count + 1) * (Real.exp threshold) ^ 2 := hproduct
    _ = Real.exp ((2 * (count : ℝ) + 3) * threshold) := by
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (threshold ^ 8) := Real.exp_le_exp.mpr hexponent

lemma odd_lower (m : ℕ) : log m ≤ 2 * oddH m := by
  refine (log_le_harmonic_floor m (Nat.cast_nonneg _)).trans ?_
  rw [Nat.floor_natCast, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2 * (j : ℝ) + 1)),
    Finset.mul_sum, harmonic]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma odd_upper (m : ℕ) : oddH m ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        (div_le_one (by positivity)).mpr (by simp)
    _ = _ := by simp

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

lemma reserve_le (hB : 10 ≤ B) (hL : L ≤ B) :
    reserve L ≤ exp (B ^ 8) := by
  unfold reserve
  exact combinatorial_le_exp hB hL

lemma moment_le (hB : 10 ≤ B) (hi : Fintype.card I ≤ B) :
    bound I ≤ exp (B ^ 8) := by
  unfold bound
  have hB0 : 0 ≤ B := by linarith
  have htwo : (2 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp 2]
  have hbase : 2 * exp (5 : ℝ) ≤ exp 7 := by
    calc
      _ ≤ exp 2 * exp 5 := mul_le_mul_of_nonneg_right htwo (exp_pos _).le
      _ = exp 7 := by rw [← exp_add]; norm_num
  have hcoefficient : (Fintype.card I : ℝ) * 7 + 2 ≤ B * 8 := by linarith
  have hpower : B * 8 ≤ B ^ 8 := by
    calc
      B * 8 ≤ B * B := mul_le_mul_of_nonneg_left (by linarith) hB0
      _ = B ^ 2 := by ring
      _ ≤ B ^ 8 := pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide)
  calc
    (2 * exp 5) ^ Fintype.card I * 2 ≤ (exp 7) ^ Fintype.card I * exp 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) htwo (by norm_num) (by positivity)
    _ = exp ((Fintype.card I : ℝ) * 7 + 2) := by rw [exp_add, exp_nat_mul]
    _ ≤ exp (B ^ 8) := exp_le_exp.mpr (hcoefficient.trans hpower)


lemma gap {b R M : ℝ} (hK : 10 ≤ K)
    (hb : 0 ≤ b) (hb' : b ≤ K ^ 4)
    (hR : 0 ≤ R) (hR' : R ≤ K) (hM : 0 ≤ M) (hM' : M ≤ K) :
    let τ := 1 / K ^ 8
    let a := R * exp (b * τ)
    let c := R + 1
    (a + c) * τ * (M + 1) ≤ c - a := by
  intro τ a c
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKne : K ≠ 0 := hK0.ne'
  have hτ0 : 0 < τ := by
    dsimp [τ]
    positivity
  have hbτ0 : 0 ≤ b * τ := mul_nonneg hb hτ0.le
  have habs : |b * τ| ≤ 1 / K ^ 4 := by
    rw [abs_of_nonneg hbτ0]
    calc
      b * τ = b * (1 / K ^ 8) := rfl
      _ ≤ K ^ 4 * (1 / K ^ 8) :=
        mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = 1 / K ^ 4 := by
        field_simp [hKne]
        try ring
  have hKpow4 : K ≤ K ^ 4 := self_le_pow_of_one_le hK1 (by decide)
  have hK4 : 1 ≤ K ^ 4 := hK1.trans hKpow4
  have hsmall : |b * τ| ≤ 1 :=
    habs.trans ((div_le_one (pow_pos hK0 4)).mpr hK4)
  have hexp : exp (b * τ) - 1 ≤ 2 * |b * τ| :=
    (abs_le.mp (Real.abs_exp_sub_one_le hsmall)).2
  have hKpow3 : K ≤ K ^ 3 := self_le_pow_of_one_le hK1 (by decide)
  have hK3 : 4 ≤ K ^ 3 := by linarith
  have hK4mul : 4 * K ≤ K ^ 4 := by
    calc
      4 * K ≤ K ^ 3 * K := mul_le_mul_of_nonneg_right hK3 hK0.le
      _ = K ^ 4 := by ring
  have hsmall_product : K * (2 * (1 / K ^ 4)) ≤ 1 / 2 := by
    rw [show K * (2 * (1 / K ^ 4)) = (2 * K) / K ^ 4 by ring,
      div_le_iff₀ (pow_pos hK0 4)]
    linarith
  have hg : a - R ≤ 1 / 2 := by
    calc
      _ = R * (exp (b * τ) - 1) := by rw [mul_sub, mul_one]
      _ ≤ R * (2 * |b * τ|) := mul_le_mul_of_nonneg_left hexp hR
      _ ≤ K * (2 * (1 / K ^ 4)) := by
        have htwo : 2 * |b * τ| ≤ 2 * (1 / K ^ 4) := by linarith
        exact mul_le_mul hR' htwo (by positivity) hK0.le
      _ ≤ 1 / 2 := hsmall_product
  have ha : 0 ≤ a := mul_nonneg hR (exp_pos _).le
  have ha_upper : a ≤ R + 1 / 2 := by linarith
  have hsum : a + c ≤ 3 * K := by
    dsimp [c]
    linarith
  have hM1 : M + 1 ≤ 2 * K := by linarith
  have hM1_nonneg : 0 ≤ M + 1 := by linarith
  have hτ_le : τ ≤ 1 / K ^ 8 := le_rfl
  have hfirst : (a + c) * τ ≤ (3 * K) * (1 / K ^ 8) :=
    mul_le_mul hsum hτ_le hτ0.le (by positivity)
  have hleft : (a + c) * τ * (M + 1) ≤ (3 * K) * (1 / K ^ 8) * (2 * K) :=
    mul_le_mul hfirst hM1 hM1_nonneg (by positivity)
  have hrewrite : (3 * K) * (1 / K ^ 8) * (2 * K) = 6 / K ^ 6 := by
    field_simp [hKne]
    try ring
  have hK6 : 12 ≤ K ^ 6 := by
    have hk2 : (10 : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK 2
    have h26 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK1 (by decide)
    exact (by norm_num : (12 : ℝ) ≤ 10 ^ 2).trans (hk2.trans h26)
  have hleft_half : (3 * K) * (1 / K ^ 8) * (2 * K) ≤ 1 / 2 := by
    rw [hrewrite, div_le_iff₀ (pow_pos hK0 6)]
    linarith
  calc
    (a + c) * τ * (M + 1) ≤ 1 / 2 := hleft.trans hleft_half
    _ ≤ c - a := by
      dsimp [c]
      linarith

lemma concentrate {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hK : 10 ≤ K)
    (hb : b ≤ K ^ 4)
    (hgap : (a + c) * (1 / K ^ 8) * (bound I + 1) ≤ c - a)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    Concentrated I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) b (1 / K ^ 8) a c := by
  have hK0 : 0 < K := by linarith only [hK]
  have hK1 : 1 ≤ K := by linarith only [hK]
  have hKne : K ≠ 0 := hK0.ne'
  have hτ0 : 0 < 1 / K ^ 8 := by positivity
  have hKpow8 : K ≤ K ^ 8 := self_le_pow_of_one_le hK1 (by decide)
  have hθ : 1 / K ^ 8 ≤ 1 :=
    (div_le_one (pow_pos hK0 8)).mpr (hK1.trans hKpow8)
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm
  have ho := ((le_log_iff_exp_le hm0).mpr hm).trans (odd_lower m)
  have ho0 : 0 < oddH m := by linarith only [ho, pow_pos hK0 20]
  have hd : 0 < (m : ℝ) ^ 3 * (p : ℝ) ^ m := by positivity
  have hK8' : 4 ≤ K ^ 8 := by linarith
  have hK12 : 4 * K ^ 12 ≤ K ^ 20 := by
    calc
      4 * K ^ 12 ≤ K ^ 8 * K ^ 12 :=
        mul_le_mul_of_nonneg_right hK8' (pow_nonneg hK0.le 12)
      _ = K ^ 20 := by ring
  have hhalf : K ^ 20 / 2 ≤ oddH m := by linarith only [ho]
  have hodd : 2 * K ^ 12 ≤ oddH m := by linarith only [hK12, ho]
  have htarget : K ^ 4 ≤ (1 / K ^ 8) * oddH m / 2 := by
    have hden : 0 < 2 * K ^ 8 := by positivity
    have hrewrite : (1 / K ^ 8) * oddH m / 2 = oddH m / (2 * K ^ 8) := by
      field_simp [hKne]
      try ring
    rw [hrewrite, le_div_iff₀ hden]
    calc
      K ^ 4 * (2 * K ^ 8) = 2 * K ^ 12 := by ring
      _ ≤ oddH m := hodd
  have hKpow4 : K ≤ K ^ 4 := self_le_pow_of_one_le hK1 (by decide)
  have hK4 : 4 ≤ K ^ 4 := by linarith
  have hinner : (1 / K ^ 8) * (K ^ 20 / 2) ≤ (1 / K ^ 8) * oddH m :=
    mul_le_mul_of_nonneg_left hhalf hτ0.le
  have hdiv :
      (1 / K ^ 8) * (K ^ 20 / 2) / 2 ≤ (1 / K ^ 8) * oddH m / 2 :=
    div_le_div_of_nonneg_right hinner (by norm_num)
  have hscale :
      (1 / K ^ 8) * (K ^ 20 / 2) / 2 * (1 / K ^ 8) ≤
        (1 / K ^ 8) * oddH m / 2 * (1 / K ^ 8) :=
    mul_le_mul_of_nonneg_right hdiv hτ0.le
  have hscale_eq : (1 / K ^ 8) * (K ^ 20 / 2) / 2 * (1 / K ^ 8) = K ^ 4 / 4 := by
    field_simp [hKne]
    try ring
  refine concentrated_of_rate ha hc hτ0 hθ hgap hp
    (div_pos ho0 hd) hd ?_ (div_mul_cancel₀ _ hd.ne') ?_ ?_
  · field_simp
    exact odd_upper m
  · exact hb.trans htarget
  · calc
      1 ≤ K ^ 4 / 4 := by linarith
      _ = (1 / K ^ 8) * (K ^ 20 / 2) / 2 * (1 / K ^ 8) := hscale_eq.symm
      _ ≤ (1 / K ^ 8) * oddH m / 2 * (1 / K ^ 8) := hscale


lemma weaken {D δ : ℝ} (h : AtScale' I m p D L H δ) : AtScale I m p D L H δ := by
  intro k _ R _ _ _ S hS A _ hA
  exact h k S hS S subset_rfl (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA

 
theorem atScale_explicit (hB : 10 ≤ B)
    (hi : Fintype.card I ≤ B) (hL : L ≤ B) (hh : 0 ≤ H) (hH : H ≤ B)
    (hBK : exp (B ^ 8) ≤ K)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    AtScale I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) L H (1 / K) := by
  have hB1 : 1 ≤ B := by linarith
  have hBpow : B ≤ B ^ 8 := self_le_pow_of_one_le hB1 (by decide)
  have hBexp : B ≤ exp (B ^ 8) := by
    calc
      B ≤ B + 1 := by linarith
      _ ≤ exp B := Real.add_one_le_exp B
      _ ≤ exp (B ^ 8) := Real.exp_le_exp.mpr hBpow
  have hBK' : B ≤ K := hBexp.trans hBK
  have hK := hB.trans hBK'
  have hK0 : 0 < K := by linarith only [hK]
  have hK1 : 1 ≤ K := by linarith only [hK]
  have hKne : K ≠ 0 := hK0.ne'
  let τ := 1 / K ^ 8
  let α := 1 / K ^ 2
  let b := L * H / α
  have hτ : 0 < τ := by unfold τ; positivity
  have hα : 0 < α := by unfold α; positivity
  have hLK : (L : ℝ) ≤ K := hL.trans hBK'
  have hHK : H ≤ K := hH.trans hBK'
  have hb : b ≤ K ^ 4 := by
    apply (div_le_iff₀ hα).mpr
    have hLH : (L : ℝ) * H ≤ K * K := mul_le_mul hLK hHK hh hK0.le
    have hKα : K ^ 4 * α = K * K := by
      dsimp [α]
      field_simp [hKne]
      try ring
    exact hLH.trans_eq hKα.symm
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm
  apply weaken
  refine atScale (b := b) (by positivity) hτ hh hα ?_ ?_ rfl ?_
  · dsimp [τ]
    exact one_div_le_one_div_of_le hK0 (self_le_pow_of_one_le hK1 (by decide))
  · dsimp [α]
    calc
      (L : ℝ) * (1 / K ^ 2) ≤ K * (1 / K ^ 2) :=
        mul_le_mul_of_nonneg_right hLK (by positivity)
      _ = 1 / K := by
        field_simp [hKne]
        try ring
  exact concentrate (by positivity) (by positivity) hK hb
    (gap hK (by unfold b; positivity) hb
      (Nat.cast_nonneg _) ((reserve_le hB hL).trans hBK)
      (by unfold bound; positivity) ((moment_le hB hi).trans hBK))
    hm hp

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
