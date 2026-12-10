import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A
import Conjectures.Goldbach.KcOmegaSatheTarget.Euler
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff

/-!
# Step 5 of Proposition 11.10 (KOA): `BlkA5` from Lemma 11.3

`Sj` is the difference of the Selberg--Delange sums (KcOmegaSelbergDelangeCoeff with `b = N`)
at `X₁ = (1 - η) N` and `X₀ = ⌈η N⌉ - 1`; the main terms at `X` are compared with `H⋆ L` at `N`
(`log X = L + O(1)`, `m_X = m + O(1/L)`), and `A_N(α_X)` with `A_N(α)` by the Lipschitz bound of
`blkEuler_proof`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## The Selberg--Delange sums with `b = N` -/

/-- the weight `r(d)` of KcOmegaSelbergDelangeCoeff with `b = N` -/
def rN (N d : ℕ) : ℝ := if Nat.Coprime d N ∧ Even ((N:ℤ) * (d:ℤ)) then rhoFn d else 0

def wSD (flat : Bool) (N n : ℕ) : ℝ :=
  if flat then (if Squarefree n then (1:ℝ) else 0) * rN N n else rN N n

def SX (flat : Bool) (N j : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if ArithmeticFunction.cardFactors n = j then wSD flat N n else 0

def mainX (N r : ℕ) (X : ℝ) : ℝ :=
  X / Real.log X * (Real.log (Real.log X) - sN N) ^ r / (r.factorial : ℝ)

lemma rSel_eq (flat : Bool) (N n : ℕ) : rSel flat N n = Sstar N * wSD flat N n := by
  have he : Even (N * n) ↔ Even ((N:ℤ) * (n:ℤ)) := by
    rw [← Nat.cast_mul, Int.even_natCast]
  have key : SNe N n = Sstar N * rN N n := by
    unfold SNe rN
    by_cases h : Nat.Coprime n N ∧ Even (N * n)
    · rw [if_pos h, if_pos ⟨h.1, he.mp h.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, he.mpr h'.2⟩), mul_zero]
  unfold rSel wSD
  cases flat
  · simp only [Bool.false_eq_true, if_false, key]
  · simp only [if_true, key]; ring

/-- `Sj` as the difference of two Selberg--Delange sums. -/
lemma Sj_eq (flat : Bool) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1/4) (N j : ℕ) (hN : 1 ≤ N) :
    Sj flat η N j = Sstar N * (SX flat N j ((1 - η) * (N:ℝ)) -
      SX flat N j (((Nat.ceil (η * (N:ℝ)) - 1 : ℕ) : ℝ))) := by
  set a : ℕ := Nat.ceil (η * (N:ℝ)) - 1 with ha
  set b : ℕ := Nat.floor ((1 - η) * (N:ℝ)) with hb
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hηN : 0 < η * (N:ℝ) := mul_pos hη hN0
  have hc1 : 1 ≤ Nat.ceil (η * (N:ℝ)) := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hηN))
  have hab : a ≤ b := by
    apply Nat.le_floor
    have h1 : ((Nat.ceil (η * (N:ℝ)) : ℕ) : ℝ) < η * (N:ℝ) + 1 := Nat.ceil_lt_add_one hηN.le
    have h2 : ((a:ℕ):ℝ) = ((Nat.ceil (η * (N:ℝ)) : ℕ) : ℝ) - 1 := by
      rw [ha, Nat.cast_sub hc1]; simp
    rw [h2]; nlinarith
  have hset : (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧
      (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧ ArithmeticFunction.cardFactors n = j) =
      (Ioc a b).filter (fun n => ArithmeticFunction.cardFactors n = j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨⟨?_, Nat.le_floor h2⟩, h3⟩
      have := Nat.ceil_le.mpr h1
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : Nat.ceil (η * (N:ℝ)) ≤ n := by omega
      have h5 : (n:ℝ) ≤ (1 - η) * (N:ℝ) :=
        (Nat.le_floor_iff (by nlinarith)).mp h2
      refine ⟨?_, Nat.ceil_le.mp h4, h5, h3⟩
      have : (n:ℝ) ≤ N := by nlinarith
      have : n ≤ N := by exact_mod_cast this
      omega
  unfold Sj
  rw [hset, Finset.sum_filter]
  have hIcc : ∀ K : ℕ, Icc 1 K = Ioc 0 K := by
    intro K; ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  unfold SX
  rw [Nat.floor_natCast, ← hb, hIcc, hIcc]
  have hcons := Finset.sum_Ioc_consecutive
    (fun n => if ArithmeticFunction.cardFactors n = j then wSD flat N n else 0)
    (Nat.zero_le a) hab
  rw [← hcons, add_sub_cancel_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs
  · exact rSel_eq flat N n
  · simp

/-- KcOmegaSelbergDelangeCoeff with `b = N`, with the objects above. -/
lemma SD_apply (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ X ^ 2 → ∀ (flat : Bool) (r : ℕ),
      (flat = false → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N) ∧
        (r:ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - sN N)) →
      (flat = true → (r:ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - sN N)) →
      ∃ G : ℝ, Tendsto (fun y : ℕ => GpSel flat N ((r:ℝ) / (Real.log (Real.log X) - sN N)) y)
          atTop (nhds G) ∧
        |SX flat N (r + 1 + varpi N) X - mainX N r X *
            (Real.exp (sN N * ((r:ℝ) / (Real.log (Real.log X) - sN N))) * G /
              Real.Gamma (1 + (r:ℝ) / (Real.log (Real.log X) - sN N)))|
          ≤ C * mainX N r X * ((r:ℝ) + 1) / (Real.log (Real.log X) - sN N) ^ 2 := by
  obtain ⟨C, hC, X0, hSD⟩ := Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff R hR
  refine ⟨C, hC, X0, ?_⟩
  intro X hX N hN hNX flat r hf ht
  have hb0 : (N:ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  have hbX : ((Int.natAbs (N:ℤ) : ℕ) : ℝ) ≤ X ^ 2 := by rw [Int.natAbs_natCast]; exact hNX
  obtain ⟨h1, h2⟩ := hSD X hX (N:ℤ) hb0 hbX
  cases flat
  · obtain ⟨hdiv, hr⟩ := hf rfl
    obtain ⟨G, hG1, hG2⟩ := h1 r hr (fun p hp hpR => Int.natCast_dvd_natCast.mpr (hdiv p hp hpR))
    simp only [Int.natAbs_natCast, Int.natCast_dvd_natCast, Int.even_natCast] at hG1 hG2
    refine ⟨G, ?_, hG2⟩
    refine hG1.congr (fun y => ?_)
    unfold GpSel Gpart
    simp only [Bool.false_eq_true, if_false]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    congr 1
    unfold Phi
    simp only [hpP, true_and]
    split_ifs <;> first | rfl | tauto
  · have hr := ht rfl
    obtain ⟨G, hG1, hG2⟩ := h2 r hr
    simp only [Int.natAbs_natCast, Int.natCast_dvd_natCast, Int.even_natCast] at hG1 hG2
    refine ⟨G, ?_, hG2⟩
    refine hG1.congr (fun y => ?_)
    unfold GpSel Gbpart
    simp only [if_true]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    congr 1
    unfold Phib
    simp only [hpP, true_and]
    split_ifs <;> first | rfl | tauto

/-! ## Real-variable estimates -/

lemma perX_core {Sst S AX A K1 C c HLv mainv ρ δ1 δ2 E : ℝ}
    (hSst : 0 ≤ Sst) (hHL : 0 ≤ HLv) (hAX0 : 0 ≤ AX) (hAX1 : AX ≤ K1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hmain : Sst * mainv = ρ * HLv) (hSD : |S - mainv * AX| ≤ C * mainv * E)
    (hρ : |ρ - c| ≤ δ1) (hα : |AX - A| ≤ K1 * δ2) (hK1 : 0 ≤ K1) (hδ2 : 0 ≤ δ2) :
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

lemma log_one_add_bounds {v : ℝ} (h1 : -1/2 ≤ v) (h2 : v ≤ 0) :
    2 * v ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ 0 := by
  have hp : 0 < 1 + v := by linarith
  refine ⟨?_, Real.log_nonpos hp.le (by linarith)⟩
  have h := Real.one_sub_inv_le_log_of_pos hp
  have h3 : 2 * v ≤ 1 - (1 + v)⁻¹ := by
    have : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
    rw [this, le_div_iff₀ hp]
    nlinarith
  linarith

lemma ratio_est {L2 s v P1 R τ c Ninv : ℝ} (r : ℕ) (hL2 : 1 ≤ L2) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1/4) (hs0 : 0 ≤ s) (hs : s ≤ τ * L2) (hv0 : -(τ/2) ≤ v) (hv1 : v ≤ 0)
    (hR : 0 < R) (hRv : 3 * R * (-v) ≤ 1) (hr : (r:ℝ) ≤ R * L2) (hP0 : 0 < P1) (hP1 : P1 ≤ 1)
    (hPc : |P1 - c| ≤ Ninv) :
    (1 - 2 * τ) * L2 ≤ L2 + Real.log (1 + v) - s ∧ (1 - τ) * L2 ≤ L2 - s ∧
    |P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r - c| ≤
      Ninv + (2 + 3 * R) * (-v) ∧
    0 ≤ P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r ∧
    P1 * (1 / (1 + v)) * ((L2 + Real.log (1 + v) - s) / (L2 - s)) ^ r ≤ 2 ∧
    |(r:ℝ) / (L2 + Real.log (1 + v) - s) - (r:ℝ) / (L2 - s)| ≤ 6 * R * (-v) ∧
    ((r:ℝ) + 1) / (L2 + Real.log (1 + v) - s) ^ 2 ≤ 4 * (R + 1) / L2 := by
  obtain ⟨hD0, hD1⟩ := log_one_add_bounds (v := v) (by linarith) hv1
  set D := Real.log (1 + v) with hD
  set m := L2 - s with hm
  set mX := L2 + D - s with hmX
  have hm1 : (1 - τ) * L2 ≤ m := by rw [hm]; nlinarith
  have hm0 : 0 < m := by nlinarith
  have hmX1 : (1 - 2 * τ) * L2 ≤ mX := by
    rw [hmX]; nlinarith
  have hmX0 : L2 / 2 ≤ mX := by nlinarith
  have hmXp : 0 < mX := by linarith
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  -- P2 = 1/(1+v)
  have hv1' : 0 < 1 + v := by linarith
  have hP2a : 1 ≤ 1 / (1 + v) := by rw [le_div_iff₀ hv1']; linarith
  have hP2b : 1 / (1 + v) ≤ 1 + 2 * (-v) := by
    rw [div_le_iff₀ hv1']; nlinarith
  -- P3 = (mX/m)^r
  set t := D / m with ht
  have hmXD : mX = m + D := by rw [hmX, hm]; ring
  have hmXm : mX / m = 1 + t := by rw [ht, hmXD, add_div, div_self hm0.ne']
  have hRLv : 0 ≤ R * L2 * (-v) :=
    mul_nonneg (mul_nonneg hR.le (by linarith)) (by linarith)
  have h34 : (3/4:ℝ) ≤ (1 - τ) * L2 := by nlinarith
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hD1 hm0.le
  have hrt : -(3 * R * (-v)) ≤ (r:ℝ) * t := by
    rw [ht, mul_div_assoc', le_div_iff₀ hm0]
    have h1 : (r:ℝ) * (2 * v) ≤ (r:ℝ) * D := mul_le_mul_of_nonneg_left hD0 hr0
    have h2 : (r:ℝ) * (-v) ≤ R * L2 * (-v) := mul_le_mul_of_nonneg_right hr (by linarith)
    have h3 : 3 * R * (-v) * ((1 - τ) * L2) ≤ 3 * R * (-v) * m :=
      mul_le_mul_of_nonneg_left hm1 (by nlinarith)
    have h4 : (9/4) * (R * L2 * (-v)) ≤ 3 * R * (-v) * ((1 - τ) * L2) := by
      have := mul_nonneg hRLv (by linarith : (0:ℝ) ≤ 1/4 - τ)
      nlinarith
    linarith
  have ht1 : -(1:ℝ) ≤ t := by
    rw [ht, le_div_iff₀ hm0]; linarith
  have ht2 : -2 ≤ t := by linarith
  have hP3a : 1 - 3 * R * (-v) ≤ (mX / m) ^ r := by
    rw [hmXm]; have := one_add_mul_le_pow ht2 r; linarith
  have hP3b : (mX / m) ^ r ≤ 1 := by
    rw [hmXm]; apply pow_le_one₀ <;> linarith
  have hP3c : 0 ≤ 1 - 3 * R * (-v) := by linarith
  have hP3d : 0 ≤ (mX / m) ^ r := le_trans hP3c hP3a
  set ρ := P1 * (1 / (1 + v)) * (mX / m) ^ r with hρ
  have hρu : ρ ≤ P1 + 2 * (-v) := by
    have : ρ ≤ P1 * (1 / (1 + v)) := by
      rw [hρ]; exact mul_le_of_le_one_right (by positivity) hP3b
    have h2 : P1 * (1 / (1 + v)) ≤ P1 * (1 + 2 * (-v)) := mul_le_mul_of_nonneg_left hP2b hP0.le
    nlinarith
  have hρl : P1 - 3 * R * (-v) ≤ ρ := by
    have h1 : P1 * (mX / m) ^ r ≤ ρ := by
      rw [hρ]
      have : P1 * (mX / m) ^ r * 1 ≤ P1 * (mX / m) ^ r * (1 / (1 + v)) :=
        mul_le_mul_of_nonneg_left hP2a (mul_nonneg hP0.le hP3d)
      linarith
    have h2 : P1 * (1 - 3 * R * (-v)) ≤ P1 * (mX / m) ^ r := mul_le_mul_of_nonneg_left hP3a hP0.le
    nlinarith
  have hPc' := abs_le.mp hPc
  refine ⟨hmX1, hm1, ?_, ?_, ?_, ?_, ?_⟩
  · have hv' : 0 ≤ -v := by linarith
    have hRv' : 0 ≤ R * (-v) := mul_nonneg hR.le hv'
    rw [abs_le]; constructor <;> linarith
  · exact mul_nonneg (mul_nonneg hP0.le (le_trans zero_le_one hP2a)) hP3d
  · linarith
  · have hdiff : (r:ℝ) / mX - (r:ℝ) / m = (r:ℝ) * (-D) / (mX * m) := by
      rw [div_sub_div _ _ hmXp.ne' hm0.ne', hmXD]; ring
    have hnn : 0 ≤ (r:ℝ) * (-D) / (mX * m) :=
      div_nonneg (mul_nonneg hr0 (by linarith)) (mul_pos hmXp hm0).le
    rw [hdiff, abs_of_nonneg hnn, div_le_iff₀ (mul_pos hmXp hm0)]
    have h1 : (r:ℝ) * (-D) ≤ (r:ℝ) * (2 * (-v)) := mul_le_mul_of_nonneg_left (by linarith) hr0
    have h2 : (r:ℝ) * (2 * (-v)) ≤ R * L2 * (2 * (-v)) := mul_le_mul_of_nonneg_right hr (by linarith)
    have h3 : (L2 / 2) * ((1 - τ) * L2) ≤ mX * m := mul_le_mul hmX0 hm1 (by linarith) hmXp.le
    have h4 : 0 ≤ 6 * R * (-v) := by
      have := mul_nonneg hR.le (by linarith : (0:ℝ) ≤ -v); linarith
    have h5 : 6 * R * (-v) * ((L2 / 2) * ((1 - τ) * L2)) ≤ 6 * R * (-v) * (mX * m) :=
      mul_le_mul_of_nonneg_left h3 h4
    have h6 : R * L2 * (2 * (-v)) ≤ 6 * R * (-v) * ((L2 / 2) * ((1 - τ) * L2)) := by
      have e : 6 * R * (-v) * ((L2 / 2) * ((1 - τ) * L2)) = (R * L2 * (-v)) * (3 * ((1 - τ) * L2)) := by
        ring
      rw [e]
      have : (2:ℝ) ≤ 3 * ((1 - τ) * L2) := by linarith
      calc R * L2 * (2 * (-v)) = (R * L2 * (-v)) * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hRLv
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : (r:ℝ) + 1 ≤ (R + 1) * L2 := by linarith
    have h2 : (L2 / 2) ^ 2 ≤ mX ^ 2 := pow_le_pow_left₀ (by linarith) hmX0 2
    have h3 : ((r:ℝ) + 1) * L2 ≤ (R + 1) * L2 * L2 := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : 4 * (R + 1) * (L2 / 2) ^ 2 ≤ 4 * (R + 1) * mX ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : (R + 1) * L2 * L2 = 4 * (R + 1) * (L2 / 2) ^ 2 := by ring
    linarith

/-! ## Step 5 -/

set_option maxHeartbeats 4000000 in
theorem blkA5_proof : BlkA5 := by
  intro R hR η hη hη4 ε hε
  obtain ⟨K1, hK1, hE'⟩ := blkEuler_proof R hR
  obtain ⟨C, hC, X0, hSD⟩ := SD_apply R hR
  have hpR := lt_pR R
  set Q' : ℝ := min (R + 1/2) (R + ((pR R : ℝ) - R) / 4) with hQ'def
  have hQ' : R < Q' := lt_min (by linarith) (by linarith)
  have hQ'0 : 0 < Q' := by linarith
  have hQg : Q' ≤ (R + (R + (pR R : ℝ)) / 2) / 2 := by
    have := min_le_right (R + 1/2) (R + ((pR R : ℝ) - R) / 4); linarith
  have hQf : Q' ≤ (R + (R + 1)) / 2 := by
    have := min_le_left (R + 1/2) (R + ((pR R : ℝ) - R) / 4); linarith
  have hQq : ∀ flat : Bool, Q' ≤ Rq flat R := by
    intro flat; cases flat
    · simp only [Rq, Bool.false_eq_true, if_false]; linarith
    · simp only [Rq, if_true]; linarith
  set τ : ℝ := min (1/4) ((Q' - R) / (2 * Q')) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hτ1 : τ ≤ 1/4 := min_le_left _ _
  have hτ2 : τ ≤ (Q' - R) / (2 * Q') := min_le_right _ _
  have hRQ : R ≤ Q' * (1 - 2 * τ) := by
    have h := mul_le_mul_of_nonneg_left hτ2 (by linarith : (0:ℝ) ≤ 2 * Q')
    rw [mul_div_cancel₀ _ (by positivity)] at h
    nlinarith
  set ℓ : ℝ := Real.log (2 / η) with hℓdef
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  -- thresholds
  set Λ : ℝ := max 1 (max (2 * ℓ / τ) (max (3 * R * ℓ) (8 * K1 * (2 + 9 * R) * ℓ / ε)))
    with hΛdef
  set Λ2 : ℝ := max 1 (64 * C * (R + 1) / ε) with hΛ2def
  set Nc : ℝ := max 2 (max (8 * K1 / ε) (max ((|X0| + 1) / η) (max (2 / η) (4 / η ^ 2))))
    with hNcdef
  obtain ⟨N1, hN1⟩ := sN_small τ hτ0
  have htN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htN
  have htL2 : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htL
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (htL.eventually (eventually_ge_atTop Λ))
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 (htL2.eventually (eventually_ge_atTop Λ2))
  obtain ⟨N4, hN4⟩ := eventually_atTop.1 (htN.eventually (eventually_ge_atTop Nc))
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro N hN flat hdiv j hj1 hjR
  have hNa : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNd : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hL21, hsτ, _⟩ := hN1 N hNa
  have hLΛ : Λ ≤ Real.log (N:ℝ) := hN2 N hNb
  have hL2Λ : Λ2 ≤ Real.log (Real.log (N:ℝ)) := hN3 N hNc
  have hNN : Nc ≤ (N:ℝ) := hN4 N hNd
  set L := Real.log (N:ℝ) with hLdef
  set L2 := Real.log L with hL2def
  set s := sN N with hsdef
  set r : ℕ := j - 1 - varpi N with hr
  have hNge2 : (2:ℝ) ≤ N := le_trans (le_max_left _ _) hNN
  have hN0 : (0:ℝ) < N := by linarith
  have hN1' : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hL1 : 1 ≤ L := le_trans hΛ1 hLΛ
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ s := sN_nonneg N
  have hrR : (r:ℝ) ≤ R * L2 := by
    have : ((r:ℕ):ℝ) = (j:ℝ) - 1 - (varpi N : ℝ) := by
      rw [hr]
      have h3 : varpi N + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  have hj : j = r + 1 + varpi N := by omega
  -- α at N
  have hτL : 0 ≤ τ * L2 := mul_nonneg hτ0.le (by linarith)
  have hm1 : (1 - τ) * L2 ≤ L2 - s := by linarith
  have hm0 : 0 < L2 - s := by
    have : τ * L2 ≤ (1/4) * L2 := mul_le_mul_of_nonneg_right hτ1 (by linarith)
    linarith
  have hmN : mN N = L2 - s := rfl
  set α : ℝ := (r:ℝ) / mN N with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef, hmN]; positivity
  have hαQ : α ≤ Q' := by
    rw [hαdef, hmN, div_le_iff₀ hm0]
    have : (1 - 2 * τ) * L2 ≤ L2 - s := by linarith
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith)
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * (L2 - s) := mul_le_mul_of_nonneg_left this hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith
  have hEul := hE' flat N hN1' hdiv
  obtain ⟨_, hAlo, hAhi⟩ := hEul.1 α hα0 (hαQ.trans (hQq flat))
  set A := Afun flat N α with hAdef
  -- HL ≥ 0
  have hHL0 : 0 ≤ HL N r := by
    unfold HL Hstar
    apply mul_nonneg _ hL0.le
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (mul_nonneg (Sstar_nonneg N) hN0.le)
    rw [hmN]; exact pow_nonneg hm0.le r
  have hK0 : 0 < K1 := by linarith
  -- the estimate at one end point
  have key : ∀ X c : ℝ, 0 ≤ c → c ≤ 1 → X0 ≤ X → (N:ℝ) ≤ X ^ 2 → 0 < X → X ≤ N →
      |X / N - c| ≤ 1 / N → η / 2 ≤ X / N →
      |Sstar N * SX flat N j X - c * A * HL N r| ≤ (ε / 2) * HL N r := by
    intro X c hc0 hc1 hX0 hXN2 hXp hXN hXc hXη
    set P1 := X / N with hP1
    have hP0 : 0 < P1 := div_pos hXp hN0
    have hP1' : P1 ≤ 1 := by rw [hP1, div_le_one hN0]; exact hXN
    set u := Real.log P1 with hu
    have hu1 : u ≤ 0 := Real.log_nonpos hP0.le hP1'
    have hu0 : -ℓ ≤ u := by
      rw [hu, hℓdef, ← Real.log_inv]
      have : (2 / η)⁻¹ = η / 2 := by field_simp
      rw [this]
      exact Real.log_le_log (by positivity) hXη
    set v := u / L with hv
    have hv1 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu1 hL0.le
    have hvℓ : -v ≤ ℓ / L := by
      rw [hv, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hL0.le
    have hℓL1 : ℓ / L ≤ τ / 2 := by
      rw [div_le_iff₀ hL0]
      have : 2 * ℓ / τ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
      rw [div_le_iff₀ hτ0] at this; linarith
    have hℓL2 : 3 * R * (ℓ / L) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hL0]
      exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        hLΛ
    have hℓL3 : K1 * (2 + 9 * R) * (ℓ / L) ≤ ε / 8 := by
      have h : 8 * K1 * (2 + 9 * R) * ℓ / ε ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          hLΛ
      rw [div_le_iff₀ hε] at h
      rw [← mul_div_assoc, div_le_iff₀ hL0]
      linarith
    have hv0 : -(τ / 2) ≤ v := by linarith
    have hRv : 3 * R * (-v) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hvℓ (by linarith : (0:ℝ) ≤ 3 * R)
      linarith
    obtain ⟨hmX1, _, hρc, hρ0, hρ2, hαX, hE⟩ :=
      ratio_est (L2 := L2) (s := s) (v := v) (P1 := P1) (R := R) (τ := τ) (c := c)
        (Ninv := 1 / N) r hL21 hτ0.le hτ1 hs0 hsτ hv0 hv1 hR hRv hrR hP0 hP1' hXc
    -- log X and log log X
    have hX : X = N * P1 := by rw [hP1]; field_simp
    have hLX : Real.log X = L * (1 + v) := by
      rw [hX, Real.log_mul hN0.ne' hP0.ne', hv, ← hLdef, ← hu]; field_simp
    have h1v : 0 < 1 + v := by linarith
    have hLLX : Real.log (Real.log X) = L2 + Real.log (1 + v) := by
      rw [hLX, Real.log_mul hL0.ne' h1v.ne']
    set mX := L2 + Real.log (1 + v) - s with hmXdef
    have hmXe : Real.log (Real.log X) - sN N = mX := by rw [hLLX]
    have hmXp : 0 < mX := by
      have : 0 < (1 - 2 * τ) * L2 := mul_pos (by linarith) (by linarith)
      linarith
    -- Selberg--Delange at X
    have hrX : (r:ℝ) ≤ Q' * mX := by
      have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith)
      have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * mX := mul_le_mul_of_nonneg_left hmX1 hQ'0.le
      have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
      linarith
    have hcondF : flat = false → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N) ∧
        (r:ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - sN N) := by
      intro hf
      refine ⟨?_, ?_⟩
      · rcases hdiv with h | h
        · rw [hf] at h; exact absurd h (by simp)
        · exact h
      · rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQg hmXp.le)
    have hcondT : flat = true →
        (r:ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - sN N) := by
      intro _
      rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQf hmXp.le)
    obtain ⟨G, hG1, hG2⟩ := hSD X hX0 N hN1' hXN2 flat r hcondF hcondT
    rw [hmXe] at hG1 hG2
    set αX : ℝ := (r:ℝ) / mX with hαXdef
    have hαX0 : 0 ≤ αX := by positivity
    have hαXQ : αX ≤ Q' := by rw [hαXdef, div_le_iff₀ hmXp]; linarith
    obtain ⟨hT, hAXlo, hAXhi⟩ := hEul.1 αX hαX0 (hαXQ.trans (hQq flat))
    have hGeq : G = Glim flat N αX := tendsto_nhds_unique hG1 hT
    have hAX : Real.exp (sN N * αX) * G / Real.Gamma (1 + αX) = Afun flat N αX := by
      rw [hGeq]; rfl
    rw [hAX, ← hj] at hG2
    have hLip := hEul.2 αX α hαX0 (hαXQ.trans (hQq flat)) hα0 (hαQ.trans (hQq flat))
    have hαd : |αX - α| ≤ 6 * R * (-v) := by
      rw [hαXdef, hαdef, hmN]; exact hαX
    have hLip' : |Afun flat N αX - A| ≤ K1 * (6 * R * (-v)) :=
      hLip.trans (mul_le_mul_of_nonneg_left hαd hK0.le)
    -- the main-term identity
    have hmain : Sstar N * mainX N r X =
        (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * HL N r := by
      unfold mainX HL Hstar
      rw [hmXe, hLX, hmN, div_pow, ← hLdef, hX]
      have hLne : L ≠ 0 := hL0.ne'
      have hvne : 1 + v ≠ 0 := h1v.ne'
      have hmne : (L2 - s) ^ r ≠ 0 := pow_ne_zero _ hm0.ne'
      have hNne : (N:ℝ) ≠ 0 := hN0.ne'
      field_simp
    have hSDf : |SX flat N j X - mainX N r X * Afun flat N αX| ≤
        C * mainX N r X * (((r:ℝ) + 1) / mX ^ 2) := by
      rw [← mul_div_assoc]; exact hG2
    have hcore := perX_core (Sst := Sstar N) (A := A) (c := c) (Sstar_nonneg N) hHL0
      (le_trans (by positivity) hAXlo) hAXhi hc0 hc1 hmain hSDf hρc hLip' hK0.le
      (by have := mul_nonneg hR.le (by linarith : (0:ℝ) ≤ -v); linarith)
    refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hHL0)
    -- the three error terms
    have e1 : K1 * (1 / (N:ℝ)) ≤ ε / 8 := by
      have h : 8 * K1 / ε ≤ (N:ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNN
      rw [div_le_iff₀ hε] at h
      rw [mul_one_div, div_le_iff₀ hN0]; linarith
    have e2 : K1 * ((2 + 3 * R) * (-v)) + K1 * (6 * R * (-v)) ≤ ε / 8 := by
      have h := mul_le_mul_of_nonneg_left hvℓ (by positivity : (0:ℝ) ≤ K1 * (2 + 9 * R))
      have e : K1 * ((2 + 3 * R) * (-v)) + K1 * (6 * R * (-v)) = K1 * (2 + 9 * R) * (-v) := by
        ring
      rw [e]; linarith
    have e3 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * (((r:ℝ) + 1) / mX ^ 2)
        ≤ ε / 8 := by
      have h1 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) ≤ C * 2 :=
        mul_le_mul_of_nonneg_left hρ2 hC.le
      have h2 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ r) * (((r:ℝ) + 1) / mX ^ 2) ≤
          C * 2 * (4 * (R + 1) / L2) :=
        mul_le_mul h1 hE (by positivity) (by positivity)
      have h3 : C * 2 * (4 * (R + 1) / L2) ≤ ε / 8 := by
        have h : 64 * C * (R + 1) / ε ≤ L2 := le_trans (le_max_right _ _) hL2Λ
        rw [div_le_iff₀ hε] at h
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have e4 : K1 * (1 / (N:ℝ) + (2 + 3 * R) * (-v)) = K1 * (1 / (N:ℝ)) +
        K1 * ((2 + 3 * R) * (-v)) := by ring
    rw [e4]
    linarith
  -- the two end points
  set a : ℕ := Nat.ceil (η * (N:ℝ)) - 1 with ha
  have hηN : 0 < η * (N:ℝ) := mul_pos hη hN0
  have hc1 : 1 ≤ Nat.ceil (η * (N:ℝ)) := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hηN))
  have hacast : ((a:ℕ):ℝ) = ((Nat.ceil (η * (N:ℝ)) : ℕ) : ℝ) - 1 := by
    rw [ha, Nat.cast_sub hc1]; simp
  have ha1 : ((a:ℕ):ℝ) ≤ η * N := by
    have := Nat.ceil_lt_add_one hηN.le; rw [hacast]; linarith
  have ha2 : η * N - 1 ≤ ((a:ℕ):ℝ) := by
    have := Nat.le_ceil (η * (N:ℝ)); rw [hacast]; linarith
  have hNη1 : (|X0| + 1) / η ≤ (N:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNN
  have hNη2 : 2 / η ≤ (N:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hNN
  have hNη3 : 4 / η ^ 2 ≤ (N:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hNN
  rw [div_le_iff₀ hη] at hNη1 hNη2
  rw [div_le_iff₀ (by positivity)] at hNη3
  have hX0a : X0 ≤ ((a:ℕ):ℝ) := by
    have := le_abs_self X0; linarith
  have hηhalf : η * N / 2 ≤ ((a:ℕ):ℝ) := by linarith
  have hsq : ∀ X : ℝ, η * N / 2 ≤ X → (N:ℝ) ≤ X ^ 2 := by
    intro X hX
    have h0 : 0 ≤ η * N / 2 := by positivity
    have h1 := pow_le_pow_left₀ h0 hX 2
    have h2 : (η * N / 2) ^ 2 = (N * η ^ 2) * N / 4 := by ring
    have h3 : 4 * (N:ℝ) ≤ (N * η ^ 2) * N := mul_le_mul_of_nonneg_right hNη3 hN0.le
    linarith only [h1, h2, h3]
  have hle1 : η * (N:ℝ) ≤ (1 - η) * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
  have hle2 : (1 - η) * (N:ℝ) ≤ 1 * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
  have hk1 := key ((1 - η) * N) (1 - η) (by linarith) (by linarith)
    (by linarith) (hsq _ (by linarith)) (mul_pos (by linarith) hN0) (by linarith)
    (by rw [mul_div_assoc, div_self hN0.ne', mul_one, sub_self, abs_zero]; positivity)
    (by rw [mul_div_assoc, div_self hN0.ne', mul_one]; linarith)
  have hk0 := key ((a:ℕ):ℝ) η hη.le (by linarith) hX0a (hsq _ hηhalf) (by linarith)
    (by linarith)
    (by
      have e : ((a:ℕ):ℝ) / N - η = (((a:ℕ):ℝ) - η * N) / N := by field_simp
      rw [e, abs_div, abs_of_pos hN0, div_le_div_iff_of_pos_right hN0, abs_le]
      constructor <;> linarith)
    (by rw [le_div_iff₀ hN0]; linarith)
  rw [Sj_eq flat η hη hη4 N j hN1']
  have e : Sstar N * (SX flat N j ((1 - η) * N) - SX flat N j ((a:ℕ):ℝ)) -
      (1 - 2 * η) * A * HL N r =
      (Sstar N * SX flat N j ((1 - η) * N) - (1 - η) * A * HL N r) -
      (Sstar N * SX flat N j ((a:ℕ):ℝ) - η * A * HL N r) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

end

end KcSatheTarget
