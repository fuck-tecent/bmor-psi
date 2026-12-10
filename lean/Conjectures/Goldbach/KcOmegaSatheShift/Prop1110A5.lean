import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff

/-!
# Step 5 of Proposition 11.10 (`BlkA5`): Selberg--Delange evaluation of `Sj`
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA5

/-! ## Selberg--Delange sums for fixed nonzero shift `b` -/

def rb (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rhoFn d else 0

def wSD (flat : Bool) (b : ℤ) (n : ℕ) : ℝ :=
  if flat then (if Squarefree n then (1 : ℝ) else 0) * rb b n else rb b n

def SX (flat : Bool) (b : ℤ) (j : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if ArithmeticFunction.cardFactors n = j then wSD flat b n else 0

def mainX (b : ℤ) (r : ℕ) (X : ℝ) : ℝ :=
  X / Real.log X * (Real.log (Real.log X) - sb b) ^ r / (r.factorial : ℝ)

lemma rSel_eq (flat : Bool) (b : ℤ) (n : ℕ) : rSel flat b n = Sb b * wSD flat b n := by
  have key : Sbe b n = Sb b * rb b n := by
    unfold Sbe rb
    split_ifs <;> simp
  unfold rSel wSD
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte, key]
  · simp only [↓reduceIte, key]; ring

/-- `Sj` as the difference of two Selberg--Delange sums. -/
lemma Sj_eq (flat : Bool) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (b : ℤ) (x j : ℕ)
    (hx : 1 ≤ x) (hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ)) :
    Sj flat η b x j = Sb b * (SX flat b j ((x : ℝ) - (b : ℝ)) -
      SX flat b j (((Nat.ceil (η * (x : ℝ) - (b : ℝ)) - 1 : ℕ) : ℝ))) := by
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
    have := le_abs_self (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
    have := neg_abs_le (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlo_pos : 2 ≤ η * (x : ℝ) - (b : ℝ) := by linarith
  set a : ℕ := Nat.ceil (η * (x : ℝ) - (b : ℝ)) - 1 with ha
  set c : ℕ := Nat.floor ((x : ℝ) - (b : ℝ)) with hc
  have hc1 : 1 ≤ Nat.ceil (η * (x : ℝ) - (b : ℝ)) := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  have hab : a ≤ c := by
    apply Nat.le_floor
    have h1 : ((Nat.ceil (η * (x : ℝ) - (b : ℝ)) : ℕ) : ℝ) < η * (x : ℝ) - (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : ((a : ℕ) : ℝ) = ((Nat.ceil (η * (x : ℝ) - (b : ℝ)) : ℕ) : ℝ) - 1 := by
      rw [ha, Nat.cast_sub hc1]; simp
    rw [h2]; nlinarith
  have hset : (Finset.range (x + Int.natAbs b + 1)).filter (fun n : ℕ =>
      η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧ (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        ArithmeticFunction.cardFactors n = j) =
      (Ioc a c).filter (fun n => ArithmeticFunction.cardFactors n = j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨⟨?_, Nat.le_floor (by linarith)⟩, h3⟩
      have := Nat.ceil_le.mpr (show η * (x : ℝ) - (b : ℝ) ≤ (n : ℝ) by linarith)
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : Nat.ceil (η * (x : ℝ) - (b : ℝ)) ≤ n := by omega
      have h5 : (n : ℝ) ≤ (x : ℝ) - (b : ℝ) :=
        (Nat.le_floor_iff (by nlinarith)).mp h2
      have h6 : η * (x : ℝ) - (b : ℝ) ≤ (n : ℝ) := Nat.ceil_le.mp h4
      refine ⟨?_, by linarith, by linarith, h3⟩
      have h7 : (n : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by push_cast; linarith
      have h8 : n ≤ x + Int.natAbs b := by exact_mod_cast h7
      omega
  unfold Sj
  rw [hset, Finset.sum_filter]
  have hIcc : ∀ K : ℕ, Icc 1 K = Ioc 0 K := by
    intro K; ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  unfold SX
  rw [Nat.floor_natCast, ← hc, hIcc, hIcc]
  have hcons := Finset.sum_Ioc_consecutive
    (fun n => if ArithmeticFunction.cardFactors n = j then wSD flat b n else 0)
    (Nat.zero_le a) hab
  rw [← hcons, add_sub_cancel_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · exact rSel_eq flat b n
  · simp

/-- `KcOmegaSelbergDelangeCoeff` specialised to our `SX`, `mainX`, `GpSel`. -/
lemma SD_apply (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 → ∀ (flat : Bool) (r : ℕ),
      (flat = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) ∧
        (r : ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - sb b)) →
      (flat = true → (r : ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - sb b)) →
      ∃ G : ℝ, Tendsto (fun y : ℕ => GpSel flat b ((r : ℝ) / (Real.log (Real.log X) - sb b)) y)
          atTop (nhds G) ∧
        |SX flat b (r + 1 + varpi b) X - mainX b r X *
            (Real.exp (sb b * ((r : ℝ) / (Real.log (Real.log X) - sb b))) * G /
              Real.Gamma (1 + (r : ℝ) / (Real.log (Real.log X) - sb b)))|
          ≤ C * mainX b r X * ((r : ℝ) + 1) / (Real.log (Real.log X) - sb b) ^ 2 := by
  obtain ⟨C, hC, X0, hSD⟩ := Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff R hR
  refine ⟨C, hC, X0, ?_⟩
  intro X hX b hb hbX flat r hf ht
  obtain ⟨h1, h2⟩ := hSD X hX b hb hbX
  cases flat
  · obtain ⟨hdiv, hr⟩ := hf rfl
    obtain ⟨G, hG1, hG2⟩ := h1 r hr hdiv
    refine ⟨G, ?_, hG2⟩
    refine hG1.congr (fun y => ?_)
    unfold GpSel Gpart
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    congr 1
    unfold Phi
    simp only [hpP, true_and]
    split_ifs <;> rfl
  · have hr := ht rfl
    obtain ⟨G, hG1, hG2⟩ := h2 r hr
    refine ⟨G, ?_, hG2⟩
    refine hG1.congr (fun y => ?_)
    unfold GpSel Gbpart
    simp only [↓reduceIte]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    congr 1
    unfold Phib
    simp only [hpP, true_and]
    split_ifs <;> rfl

/-! ## Two-sided real-variable estimates (supporting both `b > 0` and `b < 0`) -/

lemma perX_core {Sst S AX A K1 C c HLv mainv ρ δ1 δ2 E : ℝ}
    (hSst : 0 ≤ Sst) (hHL : 0 ≤ HLv) (hAX0 : 0 ≤ AX) (hAX1 : AX ≤ K1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hmain : Sst * mainv = ρ * HLv) (hSD : |S - mainv * AX| ≤ C * mainv * E)
    (hρ : |ρ - c| ≤ δ1) (hα : |AX - A| ≤ K1 * δ2) (_hK1 : 0 ≤ K1) (_hδ2 : 0 ≤ δ2) :
    |Sst * S - c * A * HLv| ≤ (K1 * δ1 + K1 * δ2 + C * ρ * E) * HLv := by
  have e1 : Sst * S - c * A * HLv = (ρ * AX - c * A) * HLv + Sst * (S - mainv * AX) := by
    linear_combination AX * hmain
  have h2 : |ρ * AX - c * A| ≤ K1 * δ1 + K1 * δ2 := by
    have e2 : ρ * AX - c * A = (ρ - c) * AX + c * (AX - A) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have h3 : |(ρ - c) * AX| ≤ K1 * δ1 := by
      rw [abs_mul, abs_of_nonneg hAX0]
      calc |ρ - c| * AX ≤ δ1 * K1 := mul_le_mul hρ hAX1 hAX0 ((abs_nonneg _).trans hρ)
        _ = K1 * δ1 := by ring
    have h4 : |c * (AX - A)| ≤ K1 * δ2 := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc c * |AX - A| ≤ 1 * (K1 * δ2) :=
            mul_le_mul hc1 hα (abs_nonneg _) zero_le_one
        _ = K1 * δ2 := one_mul _
    linarith
  have h5 : |Sst * (S - mainv * AX)| ≤ C * ρ * E * HLv := by
    rw [abs_mul, abs_of_nonneg hSst]
    calc Sst * |S - mainv * AX| ≤ Sst * (C * mainv * E) := mul_le_mul_of_nonneg_left hSD hSst
      _ = C * E * (Sst * mainv) := by ring
      _ = C * ρ * E * HLv := by rw [hmain]; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hHL]
  have := mul_le_mul_of_nonneg_right h2 hHL
  nlinarith

lemma abs_log_one_add_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 + v)| ≤ 2 * |v| := by
  have hv1 := abs_le.mp hv
  have hp : 0 < 1 + v := by linarith
  by_cases h0 : 0 ≤ v
  · have hge : 0 ≤ Real.log (1 + v) := Real.log_nonneg (by linarith)
    have hle : Real.log (1 + v) ≤ v := by
      have := Real.log_le_sub_one_of_pos hp; linarith
    rw [abs_of_nonneg hge, abs_of_nonneg h0]; linarith
  · push Not at h0
    have hle : Real.log (1 + v) ≤ 0 := Real.log_nonpos hp.le (by linarith)
    have h1 := Real.one_sub_inv_le_log_of_pos hp
    have h2 : 2 * v ≤ 1 - (1 + v)⁻¹ := by
      have : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
      rw [this, le_div_iff₀ hp]; nlinarith
    rw [abs_of_nonpos hle, abs_of_neg h0]; linarith

lemma exp_le_one_add_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u); linarith
  have hpos : 0 < 1 - u := by linarith
  have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

lemma ratio_est_two_sided {L2 s v P1 R τ c δ0 : ℝ} (r : ℕ) (hL2 : 1 ≤ L2) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 4) (_hs0 : 0 ≤ s) (hs : s ≤ τ * L2) (hv : |v| ≤ τ / 2)
    (hR : 0 < R) (hRv : 3 * R * |v| ≤ 1 / 2) (hr : (r : ℝ) ≤ R * L2)
    (hP0 : 0 < P1) (hP2 : P1 ≤ 2) (hPc : |P1 - c| ≤ δ0) :
    (1 - 2 * τ) * L2 ≤ L2 + Real.log (1 + v) - s ∧ (1 - τ) * L2 ≤ L2 - s ∧
    |P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r - c| ≤
      δ0 + (8 + 12 * R) * |v| ∧
    0 ≤ P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r ∧
    P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r ≤ 8 ∧
    |(r : ℝ) / (L2 + Real.log (1 + v) - s) - (r : ℝ) / (L2 - s)| ≤ 6 * R * |v| ∧
    ((r : ℝ) + 1) / (L2 + Real.log (1 + v) - s) ^ 2 ≤ 4 * (R + 1) / L2 := by
  have hv_half : |v| ≤ 1 / 2 := by linarith
  have hDabs := abs_log_one_add_le hv_half
  have hDbounds := abs_le.mp hDabs
  have hvbounds := abs_le.mp hv
  set D := Real.log (1 + v) with hD
  set m := L2 - s with hm
  set mX := L2 + D - s with hmX
  have hm1 : (1 - τ) * L2 ≤ m := by rw [hm]; nlinarith
  have hm0 : 0 < m := by nlinarith
  have hmX1 : (1 - 2 * τ) * L2 ≤ mX := by rw [hmX]; nlinarith
  have hmX0 : L2 / 2 ≤ mX := by nlinarith
  have hmXp : 0 < mX := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hv1p : 1 / 2 ≤ 1 + v := by linarith
  have hv1pos : 0 < 1 + v := by linarith
  -- Q2 = 1 / (1 + v)
  have hQ2_pos : 0 < 1 / (1 + v) := by positivity
  have hQ2_le2 : 1 / (1 + v) ≤ 2 := by rw [div_le_iff₀ hv1pos]; linarith
  have hQ2_diff : |1 / (1 + v) - 1| ≤ 2 * |v| := by
    have heq : 1 / (1 + v) - 1 = (-v) / (1 + v) := by field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hv1pos, div_le_iff₀ hv1pos]
    have : 0 ≤ |v| := abs_nonneg _
    nlinarith
  -- Q3 = (mX / m) ^ r
  set t := D / m with ht
  have hmXD : mX = m + D := by rw [hmX, hm]; ring
  have hmXm : mX / m = 1 + t := by rw [ht, hmXD, add_div, div_self hm0.ne']
  have hRLv : 0 ≤ R * L2 * |v| := mul_nonneg (mul_nonneg hR.le (by linarith)) (abs_nonneg _)
  have hrt_abs : (r : ℝ) * |t| ≤ 3 * R * |v| := by
    rw [ht, abs_div, abs_of_pos hm0, mul_div_assoc', div_le_iff₀ hm0]
    have h1 : (r : ℝ) * |D| ≤ (r : ℝ) * (2 * |v|) := mul_le_mul_of_nonneg_left hDabs hr0
    have h2 : (r : ℝ) * (2 * |v|) ≤ R * L2 * (2 * |v|) := mul_le_mul_of_nonneg_right hr (by positivity)
    have h3 : 3 * R * |v| * ((1 - τ) * L2) ≤ 3 * R * |v| * m :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    have h4 : (9 / 4) * (R * L2 * |v|) ≤ 3 * R * |v| * ((1 - τ) * L2) := by
      have := mul_nonneg hRLv (by linarith : (0 : ℝ) ≤ 1 / 4 - τ)
      nlinarith
    linarith
  have ht_abs_le : |t| ≤ 1 := by
    rw [ht, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
    have : (1 - τ) * L2 ≥ 3 / 4 := by nlinarith
    linarith
  have hQ3_diff : |(mX / m) ^ r - 1| ≤ 6 * R * |v| := by
    rw [hmXm]
    by_cases ht0 : 0 ≤ t
    · have hge1 : 1 ≤ (1 + t) ^ r := one_le_pow₀ (by linarith)
      have h1 : (1 + t) ^ r ≤ Real.exp ((r : ℝ) * t) := by
        have hstep : (1 + t) ^ r ≤ (Real.exp t) ^ r :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) r
        rwa [← Real.exp_nat_mul] at hstep
      have hrt0 : 0 ≤ (r : ℝ) * t := mul_nonneg hr0 ht0
      have hrt_le : (r : ℝ) * t ≤ 3 * R * |v| := by rwa [abs_of_nonneg ht0] at hrt_abs
      have h2 := exp_le_one_add_two hrt0 (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at ht0
      have ht_ge : -2 ≤ t := by have := (abs_le.mp ht_abs_le).1; linarith
      have h1 : 1 + (r : ℝ) * t ≤ (1 + t) ^ r := one_add_mul_le_pow ht_ge r
      have h2 : (1 + t) ^ r ≤ 1 := pow_le_one₀ (by have := (abs_le.mp ht_abs_le).1; linarith) (by linarith)
      have hrt_le : -(3 * R * |v|) ≤ (r : ℝ) * t := by
        rw [abs_of_neg ht0] at hrt_abs; linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hQ3_nn : 0 ≤ (mX / m) ^ r := pow_nonneg (div_nonneg hmXp.le hm0.le) r
  have hQ3_le2 : (mX / m) ^ r ≤ 2 := by
    have := (abs_le.mp hQ3_diff).2
    linarith
  set ρ := P1 * (1 / (1 + v)) * (mX / m) ^ r with hρ
  refine ⟨hmX1, hm1, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : ρ - c = (P1 - c) + P1 * ((1 / (1 + v) - 1) * (mX / m) ^ r + ((mX / m) ^ r - 1)) := by
      rw [hρ]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    have hA : |P1 * ((1 / (1 + v) - 1) * (mX / m) ^ r + ((mX / m) ^ r - 1))| ≤
        2 * (4 * |v| + 6 * R * |v|) := by
      rw [abs_mul, abs_of_pos hP0]
      have hB : |(1 / (1 + v) - 1) * (mX / m) ^ r + ((mX / m) ^ r - 1)| ≤
          4 * |v| + 6 * R * |v| := by
        refine (abs_add_le _ _).trans ?_
        have hB1 : |(1 / (1 + v) - 1) * (mX / m) ^ r| ≤ 4 * |v| := by
          rw [abs_mul, abs_of_nonneg hQ3_nn]
          have := mul_le_mul hQ2_diff hQ3_le2 hQ3_nn (by positivity)
          linarith
        linarith
      exact mul_le_mul hP2 hB (abs_nonneg _) (by norm_num)
    linarith
  · exact mul_nonneg (mul_nonneg hP0.le hQ2_pos.le) hQ3_nn
  · calc ρ = P1 * (1 / (1 + v)) * (mX / m) ^ r := rfl
      _ ≤ (2 * 2) * 2 := mul_le_mul (mul_le_mul hP2 hQ2_le2 hQ2_pos.le (by norm_num)) hQ3_le2 hQ3_nn (by norm_num)
      _ = 8 := by norm_num
  · have hdiff : (r : ℝ) / mX - (r : ℝ) / m = (r : ℝ) * (-D) / (mX * m) := by
      rw [div_sub_div _ _ hmXp.ne' hm0.ne', hmXD]; ring
    rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_nonneg hr0, abs_of_pos (mul_pos hmXp hm0),
      div_le_iff₀ (mul_pos hmXp hm0)]
    have h1 : (r : ℝ) * |D| ≤ (r : ℝ) * (2 * |v|) := mul_le_mul_of_nonneg_left hDabs hr0
    have h2 : (r : ℝ) * (2 * |v|) ≤ R * L2 * (2 * |v|) := mul_le_mul_of_nonneg_right hr (by positivity)
    have h1τ : (3 / 4 : ℝ) ≤ 1 - τ := by linarith
    have h3 : (L2 / 2) * ((1 - τ) * L2) ≤ mX * m :=
      mul_le_mul hmX0 hm1 (mul_nonneg (by linarith) (by linarith)) hmXp.le
    have h4 : 0 ≤ 6 * R * |v| := by positivity
    have h5 : 6 * R * |v| * ((L2 / 2) * ((1 - τ) * L2)) ≤ 6 * R * |v| * (mX * m) :=
      mul_le_mul_of_nonneg_left h3 h4
    have h6 : R * L2 * (2 * |v|) ≤ 6 * R * |v| * ((L2 / 2) * ((1 - τ) * L2)) := by
      have e : 6 * R * |v| * ((L2 / 2) * ((1 - τ) * L2)) = (R * L2 * |v|) * (3 * ((1 - τ) * L2)) := by
        ring
      rw [e]
      have h34 : (3 / 4 : ℝ) ≤ (1 - τ) * L2 := by
        calc (3 / 4 : ℝ) = (3 / 4 : ℝ) * 1 := by ring
          _ ≤ (1 - τ) * L2 := mul_le_mul h1τ hL2 zero_le_one (by linarith)
      have : (2 : ℝ) ≤ 3 * ((1 - τ) * L2) := by linarith
      calc R * L2 * (2 * |v|) = (R * L2 * |v|) * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hRLv
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : (r : ℝ) + 1 ≤ (R + 1) * L2 := by linarith
    have h2 : (L2 / 2) ^ 2 ≤ mX ^ 2 := pow_le_pow_left₀ (by linarith) hmX0 2
    have h3 : ((r : ℝ) + 1) * L2 ≤ (R + 1) * L2 * L2 := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : 4 * (R + 1) * (L2 / 2) ^ 2 ≤ 4 * (R + 1) * mX ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : (R + 1) * L2 * L2 = 4 * (R + 1) * (L2 / 2) ^ 2 := by ring
    linarith

end KOA5

open KOA5

/-! ## Step 5: `blkA5_of` from `BlkEuler` -/

set_option maxHeartbeats 4000000 in
theorem blkA5_of (hE : BlkEuler) : BlkA5 := by
  intro b hb flat R hR hRC η hη hη4 ε hε
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  obtain ⟨C, hC, X0, hSD⟩ := SD_apply R hR
  have hpR := lt_pR R
  set Q' : ℝ := min (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4) with hQ'def
  have hQ' : R < Q' := lt_min (by linarith) (by linarith)
  have hQ'0 : 0 < Q' := by linarith
  have hQg : Q' ≤ (R + (R + (pR R : ℝ)) / 2) / 2 := by
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4); linarith
  have hQf : Q' ≤ (R + (R + 1)) / 2 := by
    have := min_le_left (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4); linarith
  have hQq : Q' ≤ Rq flat R := by
    cases flat
    · simp only [Rq, Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [Rq, ↓reduceIte]; linarith
  set τ : ℝ := min (1 / 4) ((Q' - R) / (2 * Q')) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ2 : τ ≤ (Q' - R) / (2 * Q') := min_le_right _ _
  have hRQ : R ≤ Q' * (1 - 2 * τ) := by
    have h := mul_le_mul_of_nonneg_left hτ2 (by linarith : (0 : ℝ) ≤ 2 * Q')
    rw [mul_div_cancel₀ _ (by positivity)] at h
    nlinarith
  set ℓ : ℝ := Real.log (2 / η) with hℓdef
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  have hlog2_le_ℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hη]; linarith)
  set B_abs : ℝ := (Int.natAbs b : ℝ) + 1 with hBabs
  have hBabs_pos : 0 < B_abs := by positivity
  set Λ : ℝ := max 1 (max (2 * ℓ / τ) (max (6 * R * ℓ) (8 * K1 * (8 + 18 * R) * ℓ / ε)))
    with hΛdef
  set Λ2 : ℝ := max 1 (256 * C * (R + 1) / ε) with hΛ2def
  set Nc : ℝ := max 4 (max (8 * K1 * B_abs / ε)
    (max ((|X0| + B_abs + 2) / η) (max (4 * B_abs / η) (4 * B_abs / η ^ 2)))) with hNcdef
  obtain ⟨x1, hx1⟩ := sb_small b τ hτ0
  obtain ⟨x2, hx2⟩ := ev_log_ge Λ
  obtain ⟨x3, hx3⟩ := ev_log2_ge Λ2
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x4, hx4⟩ := eventually_atTop.1 (htx.eventually (eventually_ge_atTop Nc))
  refine ⟨max (max x1 x2) (max x3 x4), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  obtain ⟨hL21, hsτ⟩ := hx1 x hx1'
  have hLΛ : Λ ≤ Real.log (x : ℝ) := hx2 x hx2'
  have hL2Λ : Λ2 ≤ Real.log (Real.log (x : ℝ)) := hx3 x hx3'
  have hxN : Nc ≤ (x : ℝ) := hx4 x hx4'
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  set s := sb b with hsdef
  set r : ℕ := j - 1 - varpi b with hr
  have hxge4 : (4 : ℝ) ≤ x := le_trans (le_max_left _ _) hxN
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1_nat : 1 ≤ x := by exact_mod_cast (show (1 : ℝ) ≤ x by linarith)
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLΛ
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ s := sb_nonneg b
  have hrR : (r : ℝ) ≤ R * L2 := by
    rw [hr, rp_cast j (varpi b) hj1]; exact hjR
  have hj : j = r + 1 + varpi b := by omega
  have hm1 : (1 - τ) * L2 ≤ L2 - s := by linarith
  have hm0 : 0 < L2 - s := by
    have : τ * L2 ≤ (1 / 4) * L2 := mul_le_mul_of_nonneg_right hτ1 (by linarith)
    linarith
  have hmb : mb b x = L2 - s := rfl
  set α : ℝ := (r : ℝ) / mb b x with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef, hmb]; positivity
  have hαQ : α ≤ Q' := by
    rw [hαdef, hmb, div_le_iff₀ hm0]
    have : (1 - 2 * τ) * L2 ≤ L2 - s := by linarith
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith)
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * (L2 - s) := mul_le_mul_of_nonneg_left this hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith
  have hEul := hE' flat b hb hRC
  obtain ⟨_, hAlo, hAhi⟩ := hEul.1 α hα0 (hαQ.trans hQq)
  set A := Afun flat b α with hAdef
  have hHL0 : 0 ≤ HL b x r := by
    unfold HL Hstar
    apply mul_nonneg _ hL0.le
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg (Sb_nonneg b) hx0.le)
    rw [hmb]; exact pow_nonneg hm0.le r
  have hK0 : 0 < K1 := by linarith
  -- Estimate at a single endpoint `X` with `X / x ≈ c`
  have key : ∀ X c : ℝ, 0 ≤ c → c ≤ 1 → X0 ≤ X → (Int.natAbs b : ℝ) ≤ X ^ 2 →
      0 < X → η / 2 ≤ X / x → X / x ≤ 2 → |X / x - c| ≤ B_abs / x →
      |Sb b * SX flat b j X - c * A * HL b x r| ≤ (ε / 2) * HL b x r := by
    intro X c hc0 hc1 hX0 hbX2 hXp hXlo hXhi hXc
    set P1 := X / x with hP1
    have hP0 : 0 < P1 := div_pos hXp hx0
    set u := Real.log P1 with hu
    have hu_abs : |u| ≤ ℓ := by
      rw [abs_le]
      constructor
      · rw [hu, hℓdef, ← Real.log_inv]
        have : (2 / η)⁻¹ = η / 2 := by field_simp
        rw [this]
        exact Real.log_le_log (by positivity) hXlo
      · exact le_trans (Real.log_le_log hP0 hXhi) hlog2_le_ℓ
    set v := u / L with hv
    have hv_abs : |v| ≤ ℓ / L := by
      rw [hv, abs_div, abs_of_pos hL0]
      exact div_le_div_of_nonneg_right hu_abs hL0.le
    have hℓL1 : ℓ / L ≤ τ / 2 := by
      rw [div_le_iff₀ hL0]
      have : 2 * ℓ / τ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
      rw [div_le_iff₀ hτ0] at this; linarith
    have hℓL2 : 3 * R * (ℓ / L) ≤ 1 / 2 := by
      have h : 6 * R * ℓ ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
      rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith
    have hℓL3 : K1 * (8 + 18 * R) * (ℓ / L) ≤ ε / 8 := by
      have h : 8 * K1 * (8 + 18 * R) * ℓ / ε ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
      rw [div_le_iff₀ hε] at h
      rw [← mul_div_assoc, div_le_iff₀ hL0]
      linarith
    have hv_τ : |v| ≤ τ / 2 := le_trans hv_abs hℓL1
    have hRv : 3 * R * |v| ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hv_abs (by positivity)) hℓL2
    obtain ⟨hmX1, _, hρc, hρ0, hρ8, hαX, hEbd⟩ :=
      ratio_est_two_sided (L2 := L2) (s := s) (v := v) (P1 := P1) (R := R) (τ := τ) (c := c)
        (δ0 := B_abs / x) r hL21 hτ0.le hτ1 hs0 hsτ hv_τ hR hRv hrR hP0 hXhi hXc
    have hX : X = x * P1 := by rw [hP1]; field_simp
    have hLX : Real.log X = L * (1 + v) := by
      rw [hX, Real.log_mul hx0.ne' hP0.ne', hv, ← hLdef, ← hu]; field_simp
    have h1v : 0 < 1 + v := by
      have := (abs_le.mp hv_τ).1; linarith
    have hLLX : Real.log (Real.log X) = L2 + Real.log (1 + v) := by
      rw [hLX, Real.log_mul hL0.ne' h1v.ne']
    set mX := L2 + Real.log (1 + v) - s with hmXdef
    have hmXe : Real.log (Real.log X) - sb b = mX := by rw [hLLX]
    have hmXp : 0 < mX := by
      have : 0 < (1 - 2 * τ) * L2 := mul_pos (by linarith) (by linarith)
      linarith
    have hrX : (r : ℝ) ≤ Q' * mX := by
      have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith)
      have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * mX := mul_le_mul_of_nonneg_left hmX1 hQ'0.le
      have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
      linarith
    have hcondF : flat = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) ∧
        (r : ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - sb b) := by
      intro hf
      refine ⟨?_, ?_⟩
      · subst hf; exact RCond_dvd hRC
      · rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQg hmXp.le)
    have hcondT : flat = true →
        (r : ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - sb b) := by
      intro _
      rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQf hmXp.le)
    obtain ⟨G, hG1, hG2⟩ := hSD X hX0 b hb hbX2 flat r hcondF hcondT
    rw [hmXe] at hG1 hG2
    set αX : ℝ := (r : ℝ) / mX with hαXdef
    have hαX0 : 0 ≤ αX := by positivity
    have hαXQ : αX ≤ Q' := by rw [hαXdef, div_le_iff₀ hmXp]; linarith
    obtain ⟨hT, hAXlo, hAXhi⟩ := hEul.1 αX hαX0 (hαXQ.trans hQq)
    have hGeq : G = Glim flat b αX := tendsto_nhds_unique hG1 hT
    have hAX : Real.exp (sb b * αX) * G / Real.Gamma (1 + αX) = Afun flat b αX := by
      rw [hGeq]; rfl
    rw [hAX, ← hj] at hG2
    have hLip := hEul.2 αX α hαX0 (hαXQ.trans hQq) hα0 (hαQ.trans hQq)
    have hαd : |αX - α| ≤ 6 * R * |v| := by
      rw [hαXdef, hαdef, hmb]; exact hαX
    have hLip' : |Afun flat b αX - A| ≤ K1 * (6 * R * |v|) :=
      hLip.trans (mul_le_mul_of_nonneg_left hαd hK0.le)
    have hmain : Sb b * mainX b r X =
        (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * HL b x r := by
      unfold mainX HL Hstar
      rw [hmXe, hLX, hmb, div_pow, ← hLdef, hX]
      have hLne : L ≠ 0 := hL0.ne'
      have hvne : 1 + v ≠ 0 := h1v.ne'
      have hmne : (L2 - s) ^ r ≠ 0 := pow_ne_zero _ hm0.ne'
      have hxne : (x : ℝ) ≠ 0 := hx0.ne'
      field_simp
    have hSDf : |SX flat b j X - mainX b r X * Afun flat b αX| ≤
        C * mainX b r X * (((r : ℝ) + 1) / mX ^ 2) := by
      rw [← mul_div_assoc]; exact hG2
    have hcore := perX_core (Sst := Sb b) (A := A) (c := c) (Sb_nonneg b) hHL0
      (le_trans (by positivity) hAXlo) hAXhi hc0 hc1 hmain hSDf hρc hLip' hK0.le (by positivity)
    refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hHL0)
    have e1 : K1 * (B_abs / (x : ℝ)) ≤ ε / 8 := by
      have h : 8 * K1 * B_abs / ε ≤ (x : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxN
      rw [div_le_iff₀ hε] at h
      rw [← mul_div_assoc, div_le_iff₀ hx0]; linarith
    have e2 : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) ≤ ε / 8 := by
      have h := mul_le_mul_of_nonneg_left hv_abs (by positivity : (0 : ℝ) ≤ K1 * (8 + 18 * R))
      have e : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) = K1 * (8 + 18 * R) * |v| := by ring
      rw [e]; linarith
    have e3 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * (((r : ℝ) + 1) / mX ^ 2)
        ≤ ε / 8 := by
      have h1 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) ≤ C * 8 :=
        mul_le_mul_of_nonneg_left hρ8 hC.le
      have h2 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * (((r : ℝ) + 1) / mX ^ 2) ≤
          C * 8 * (4 * (R + 1) / L2) :=
        mul_le_mul h1 hEbd (by positivity) (by positivity)
      have h3 : C * 8 * (4 * (R + 1) / L2) ≤ ε / 8 := by
        have h : 256 * C * (R + 1) / ε ≤ L2 := le_trans (le_max_right _ _) hL2Λ
        rw [div_le_iff₀ hε] at h
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have e4 : K1 * (B_abs / (x : ℝ) + (8 + 12 * R) * |v|) =
        K1 * (B_abs / (x : ℝ)) + K1 * ((8 + 12 * R) * |v|) := by ring
    rw [e4]
    linarith
  -- Endpoints: `X1 = x - b` (c = 1) and `X0_pt = ⌈η x - b⌉ - 1` (c = η)
  have hb_abs : |(b : ℝ)| = (Int.natAbs b : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
    have := le_abs_self (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by linarith [(abs_le.mp hb_abs.le).1]
  have hNη1 : (|X0| + B_abs + 2) / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxN
  have hNη2 : 4 * B_abs / η ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxN
  have hNη3 : 4 * B_abs / η ^ 2 ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxN
  rw [div_le_iff₀ hη] at hNη1 hNη2
  rw [div_le_iff₀ (by positivity)] at hNη3
  have hηx_big : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by linarith
  set a : ℕ := Nat.ceil (η * (x : ℝ) - (b : ℝ)) - 1 with ha
  have hlo_pos : 2 ≤ η * (x : ℝ) - (b : ℝ) := by linarith
  have hc1 : 1 ≤ Nat.ceil (η * (x : ℝ) - (b : ℝ)) := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  have hacast : ((a : ℕ) : ℝ) = ((Nat.ceil (η * (x : ℝ) - (b : ℝ)) : ℕ) : ℝ) - 1 := by
    rw [ha, Nat.cast_sub hc1]; simp
  have ha1 : ((a : ℕ) : ℝ) ≤ η * (x : ℝ) - (b : ℝ) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ η * (x : ℝ) - (b : ℝ))
    rw [hacast]; linarith
  have ha2 : η * (x : ℝ) - (b : ℝ) - 1 ≤ ((a : ℕ) : ℝ) := by
    have := Nat.le_ceil (η * (x : ℝ) - (b : ℝ))
    rw [hacast]; linarith
  have hηhalf : η * (x : ℝ) / 2 ≤ ((a : ℕ) : ℝ) := by linarith
  have hsq : ∀ X : ℝ, η * (x : ℝ) / 2 ≤ X → (Int.natAbs b : ℝ) ≤ X ^ 2 := by
    intro X hX
    have h0 : 0 ≤ η * (x : ℝ) / 2 := by positivity
    have h1 := pow_le_pow_left₀ h0 hX 2
    have h2 : (η * (x : ℝ) / 2) ^ 2 = ((x : ℝ) * η ^ 2) * (x : ℝ) / 4 := by ring
    have h3 : 4 * B_abs * (x : ℝ) ≤ ((x : ℝ) * η ^ 2) * (x : ℝ) :=
      mul_le_mul_of_nonneg_right hNη3 hx0.le
    have h4 : (Int.natAbs b : ℝ) ≤ B_abs * (x : ℝ) := by nlinarith
    linarith only [h1, h2, h3, h4]
  have hX0_a : X0 ≤ ((a : ℕ) : ℝ) := by
    have := le_abs_self X0; linarith
  have hX1_ge_a : ((a : ℕ) : ℝ) ≤ (x : ℝ) - (b : ℝ) := by nlinarith
  have hX1_le_2x : (x : ℝ) - (b : ℝ) ≤ 2 * (x : ℝ) := by nlinarith
  have hX0_le_2x : ((a : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by linarith
  have hk1 := key ((x : ℝ) - (b : ℝ)) 1 zero_le_one le_rfl (le_trans hX0_a hX1_ge_a)
    (hsq _ (le_trans hηhalf hX1_ge_a)) (by linarith)
    (by rw [le_div_iff₀ hx0]; linarith)
    (by rw [div_le_iff₀ hx0]; linarith)
    (by
      have e : ((x : ℝ) - (b : ℝ)) / (x : ℝ) - 1 = -(b : ℝ) / (x : ℝ) := by field_simp; ring
      rw [e, abs_div, abs_neg, hb_abs, abs_of_pos hx0]
      exact div_le_div_of_nonneg_right (by linarith) hx0.le)
  have hk0 := key ((a : ℕ) : ℝ) η hη.le (by linarith) hX0_a
    (hsq _ hηhalf) (by linarith)
    (by rw [le_div_iff₀ hx0]; linarith)
    (by rw [div_le_iff₀ hx0]; linarith)
    (by
      have e : ((a : ℕ) : ℝ) / (x : ℝ) - η = (((a : ℕ) : ℝ) - η * (x : ℝ)) / (x : ℝ) := by field_simp
      rw [e, abs_div, abs_of_pos hx0, div_le_div_iff_of_pos_right hx0, abs_le]
      constructor <;> linarith)
  rw [Sj_eq flat η hη hη4 b x j hx1_nat hηx_big]
  have e : Sb b * (SX flat b j ((x : ℝ) - (b : ℝ)) - SX flat b j ((a : ℕ) : ℝ)) -
      (1 - η) * A * HL b x r =
      (Sb b * SX flat b j ((x : ℝ) - (b : ℝ)) - 1 * A * HL b x r) -
      (Sb b * SX flat b j ((a : ℕ) : ℝ) - η * A * HL b x r) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

end

end KcSatheShift
