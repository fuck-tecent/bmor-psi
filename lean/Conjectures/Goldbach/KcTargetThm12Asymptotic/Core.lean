import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Glue28
import Conjectures.Goldbach.KcTargetThm12Asymptotic.GlueVaughan
import Conjectures.Goldbach.KcTargetThm12Asymptotic.TypeI
import Conjectures.Goldbach.KcTargetThm12Asymptotic.TypeII
import Conjectures.Goldbach.KcTargetThm12Asymptotic.AFacts
import Conjectures.Goldbach.KcTargetThm12Asymptotic.MainTerm
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Edge
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Phi2
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Link

/-!
Assembly of the asymptotic formula from the Type I part, the Type II part, the model sum,
the main term and the bound for the two ends of the range.
-/

namespace KcThm12

open Finset

theorem c1_norm_le (N n : ℕ) : ‖c1 N n‖ ≤ 1 := by
  unfold c1
  split_ifs with h
  · obtain ⟨hp, _, hle⟩ := h
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlogN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hnN
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hlogn.le (by linarith))]
    exact (div_le_one (by linarith)).mpr hlogN
  · simp

theorem c1_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c1 N n = 0 := by
  unfold c1
  rw [ite_eq_right]
  rintro ⟨hp, hnd, _⟩
  exact h ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)

theorem c2_norm_le (N n : ℕ) : ‖c2 N n‖ ≤ 1 := by
  unfold c2
  split_ifs <;> simp

theorem c2_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c2 N n = 0 := by
  unfold c2
  rw [ite_eq_right]
  rintro ⟨hc, _, _⟩
  exact h hc

/-- The weighted count is the sum of its middle part and of its two ends. -/
theorem Tfull_split (ε η : ℝ) (N k : ℕ) :
    Tfull ε N k = Tmid ε η N k + Tedge ε η N k := by
  unfold Tfull Tmid Tedge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ∧
      a ∣ (N - p) ∧ ((N - p) / a).Prime))
    (fun p => u0 η N ≤ p ∧ p ≤ v0 η N)
    (fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ))
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hI, hp, _, _, hd, hq⟩, hr⟩
      exact ⟨hI, hp, hr, hd, hq⟩
    · rintro ⟨hI, hp, hr, hd, hq⟩
      exact ⟨⟨hI, hp, Nat.cast_nonneg p, by exact_mod_cast hI.2, hd, hq⟩, hr⟩
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hI, hp, _, _, hd, hq⟩, hr⟩
      refine ⟨hI, hp, ?_, hd, hq⟩
      rcases Nat.lt_or_ge p (u0 η N) with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        exact hr ⟨h1, not_lt.mp h2⟩
    · rintro ⟨hI, hp, hr, hd, hq⟩
      refine ⟨⟨hI, hp, Nat.cast_nonneg p, by exact_mod_cast hI.2, hd, hq⟩, ?_⟩
      rintro ⟨h1, h2⟩
      rcases hr with h | h <;> omega

theorem Tedge_nonneg (ε η : ℝ) (N k : ℕ) : 0 ≤ Tedge ε η N k := by
  unfold Tedge
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

/-- `K * (log N) ^ (-s) ≤ t` for large `N`. -/
theorem eventually_log_rpow_neg_le (K s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.log (N : ℝ) ^ (-s) ≤ t := by
  obtain ⟨N₁, hN₁⟩ := eventually_const_rpow_le (K / t) 0 s hs
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.rpow_zero, mul_one] at h1
  have hLs : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos hL s
  rw [Real.rpow_neg hL.le]
  have h2 : K ≤ t * Real.log (N : ℝ) ^ s := by
    have := (div_le_iff₀ ht).mp h1
    linarith
  calc K * (Real.log (N : ℝ) ^ s)⁻¹ ≤ t * Real.log (N : ℝ) ^ s * (Real.log (N : ℝ) ^ s)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLs.le)
    _ = t := by field_simp

/-- `N ^ (3 / 5) ≤ t * N` for large `N`. -/
theorem eventually_pow_le (t : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ ((3 : ℝ) / 5) ≤ t * (N : ℝ) := by
  refine ⟨Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) + 1, fun N hN => ?_⟩
  have hN1 : (1 / t) ^ ((5 : ℝ) / 2) ≤ (N : ℝ) := by
    have h1 : (1 / t) ^ ((5 : ℝ) / 2) ≤ (Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hN
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have ht' : (0 : ℝ) ≤ 1 / t := by positivity
  have h25 : 1 / t ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
    calc 1 / t = ((1 / t) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_mul ht']
          norm_num
      _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow (Real.rpow_nonneg ht' _) hN1 (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have h35 : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := Real.rpow_nonneg hNpos.le _
  calc (N : ℝ) ^ ((3 : ℝ) / 5) = t * ((N : ℝ) ^ ((3 : ℝ) / 5) * (1 / t)) := by field_simp
    _ ≤ t * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h25 h35) ht.le
    _ = t * (N : ℝ) := by rw [← hsplit]

/-- Elementary facts about the middle range for large `N`. -/
theorem basic_large (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 ≤ N ∧ 1 ≤ u0 η N ∧ v0 η N < N ∧ V0 N < ((u0 η N : ℕ) : ℝ) ∧
        |((v0 η N + 1 - u0 η N : ℕ) : ℝ) - (1 - 2 * η) * (N : ℝ)| ≤ 1 := by
  obtain ⟨N₁, hN₁⟩ := eventually_pow_le (η / 2) (by positivity)
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have h3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hηN : 0 < η * (N : ℝ) := mul_pos hη hNpos
  have hu_ge : η * (N : ℝ) ≤ ((u0 η N : ℕ) : ℝ) := Nat.le_ceil _
  have hu_lt : ((u0 η N : ℕ) : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one hηN.le
  have h1η : 0 ≤ (1 - η) * (N : ℝ) := mul_nonneg (by linarith) hNpos.le
  have hv_le : ((v0 η N : ℕ) : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le h1η
  have hv_gt : (1 - η) * (N : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu1 : 1 ≤ u0 η N := by
    have : (0 : ℝ) < ((u0 η N : ℕ) : ℝ) := lt_of_lt_of_le hηN hu_ge
    exact_mod_cast this
  have hvN : v0 η N < N := by
    have : ((v0 η N : ℕ) : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast this
  have huv : u0 η N ≤ v0 η N + 1 := by
    have : ((u0 η N : ℕ) : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := by nlinarith
    have h' : u0 η N < v0 η N + 1 := by exact_mod_cast this
    exact h'.le
  refine ⟨h3, hu1, hvN, ?_, ?_⟩
  · have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 : V0 N ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
      unfold V0
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : η / 2 * (N : ℝ) < η * (N : ℝ) := by nlinarith
    linarith
  · rw [Nat.cast_sub huv]
    push_cast
    rw [abs_le]
    constructor <;> nlinarith

/-- The algebra behind the middle range. -/
theorem mid_identity (V Lg κ J Sφ Tm : ℝ) (hV : V ≠ 0) (hL : Lg ≠ 0)
    (Φ₁ Φ₂ A₁ A₂ B₁ B₂ : ℂ) (h1 : Φ₁ = A₁ + B₁) (h2 : Φ₂ = A₂ + B₂) :
    ((Tm : ℝ) : ℂ) - ((κ * J * Sφ : ℝ) : ℂ) =
      (((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁) +
        ((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂) +
        ((V * Lg : ℝ) : ℂ) * B₁ +
        ((V * κ : ℝ) : ℂ) * (Φ₂ - (((1 / V) * J * Sφ : ℝ) : ℂ)) -
        ((V * κ : ℝ) : ℂ) * B₂ := by
  have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV
  have hLc : (Lg : ℂ) ≠ 0 := by exact_mod_cast hL
  rw [h1, h2]
  push_cast
  field_simp
  ring

/-- From the five error bounds to the middle range. -/
theorem mid_core (V Lg κ S J Sφ Tm E1 E2 E3 E4 E5 : ℝ) (Φ₁ Φ₂ A₁ A₂ B₁ B₂ : ℂ)
    (hVpos : 0 < V) (hVhi : V ≤ 1) (hL : 0 < Lg) (hS : 0 < S) (hκabs : |κ| ≤ 2 * S)
    (h1 : Φ₁ = A₁ + B₁) (h2 : Φ₂ = A₂ + B₂)
    (e1 : ‖((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁‖ ≤ E1)
    (e2 : ‖A₁ - ((κ / Lg : ℝ) : ℂ) * A₂‖ ≤ E2)
    (e3 : ‖B₁‖ ≤ E3)
    (e4 : ‖Φ₂ - (((1 / V) * J * Sφ : ℝ) : ℂ)‖ ≤ E4)
    (e5 : ‖B₂‖ ≤ E5) :
    |Tm - κ * J * Sφ| ≤ E1 + Lg * E2 + Lg * E3 + 2 * S * E4 + 2 * S * E5 := by
  have hid := mid_identity V Lg κ J Sφ Tm hVpos.ne' hL.ne' Φ₁ Φ₂ A₁ A₂ B₁ B₂ h1 h2
  have hnorm : ‖((Tm : ℝ) : ℂ) - ((κ * J * Sφ : ℝ) : ℂ)‖ = |Tm - κ * J * Sφ| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm, hid]
  have hVL : ‖((V * Lg : ℝ) : ℂ)‖ ≤ Lg := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hVpos hL)]
    nlinarith
  have hVκ : ‖((V * κ : ℝ) : ℂ)‖ ≤ 2 * S := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hVpos]
    calc V * |κ| ≤ 1 * |κ| := mul_le_mul_of_nonneg_right hVhi (abs_nonneg _)
      _ ≤ 2 * S := by linarith
  have h2S : (0 : ℝ) ≤ 2 * S := by linarith
  have t2 : ‖((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂)‖ ≤ Lg * E2 := by
    rw [norm_mul]
    exact mul_le_mul hVL e2 (norm_nonneg _) hL.le
  have t3 : ‖((V * Lg : ℝ) : ℂ) * B₁‖ ≤ Lg * E3 := by
    rw [norm_mul]
    exact mul_le_mul hVL e3 (norm_nonneg _) hL.le
  have t4 : ‖((V * κ : ℝ) : ℂ) * (Φ₂ - (((1 / V) * J * Sφ : ℝ) : ℂ))‖ ≤ 2 * S * E4 := by
    rw [norm_mul]
    exact mul_le_mul hVκ e4 (norm_nonneg _) h2S
  have t5 : ‖((V * κ : ℝ) : ℂ) * B₂‖ ≤ 2 * S * E5 := by
    rw [norm_mul]
    exact mul_le_mul hVκ e5 (norm_nonneg _) h2S
  have n1 := norm_sub_le
    ((((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁) +
        ((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂) +
        ((V * Lg : ℝ) : ℂ) * B₁ +
        ((V * κ : ℝ) : ℂ) * (Φ₂ - (((1 / V) * J * Sφ : ℝ) : ℂ)))
    (((V * κ : ℝ) : ℂ) * B₂)
  have n2 := norm_add_le
    ((((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁) +
        ((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂) +
        ((V * Lg : ℝ) : ℂ) * B₁)
    (((V * κ : ℝ) : ℂ) * (Φ₂ - (((1 / V) * J * Sφ : ℝ) : ℂ)))
  have n3 := norm_add_le
    ((((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁) +
        ((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂))
    (((V * Lg : ℝ) : ℂ) * B₁)
  have n4 := norm_add_le
    (((Tm : ℝ) : ℂ) - ((V * Lg : ℝ) : ℂ) * Φ₁)
    (((V * Lg : ℝ) : ℂ) * (A₁ - ((κ / Lg : ℝ) : ℂ) * A₂))
  linarith

/-- The main term of the middle range. -/
theorem mid_main (κ S J Sφ ck τ η Nr : ℝ) (hS : 0 < S) (hκS : |κ - S| ≤ τ * S)
    (hSφ : |Sφ - ck| ≤ τ) (hSφabs : |Sφ| ≤ 2) (hJ0 : 0 ≤ J)
    (hJ : |J - (1 - 2 * η) * Nr| ≤ 1) (hJle : J ≤ 2 * Nr) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hN : 0 < Nr) (hτ : 0 < τ) (hN2τ : 2 ≤ τ * Nr) :
    |κ * J * Sφ - (1 - 2 * η) * ck * S * Nr| ≤ 6 * (τ * S * Nr) := by
  have hdec : κ * J * Sφ - (1 - 2 * η) * ck * S * Nr =
      (κ - S) * J * Sφ + S * (J - (1 - 2 * η) * Nr) * Sφ +
        S * ((1 - 2 * η) * Nr) * (Sφ - ck) := by ring
  rw [hdec]
  have hτS : 0 ≤ τ * S := by positivity
  have b1 : |(κ - S) * J * Sφ| ≤ τ * S * (2 * Nr) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hJ0]
    exact mul_le_mul (mul_le_mul hκS hJle hJ0 hτS) hSφabs (abs_nonneg _)
      (by positivity)
  have b2 : |S * (J - (1 - 2 * η) * Nr) * Sφ| ≤ S * 1 * 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hS]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hJ hS.le) hSφabs (abs_nonneg _)
      (by positivity)
  have h12 : 0 ≤ (1 - 2 * η) * Nr := mul_nonneg (by linarith) hN.le
  have h12le : (1 - 2 * η) * Nr ≤ Nr := by nlinarith
  have b3 : |S * ((1 - 2 * η) * Nr) * (Sφ - ck)| ≤ S * Nr * τ := by
    rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_nonneg h12]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h12le hS.le) hSφ (abs_nonneg _)
      (by positivity)
  have b2' : S * 1 * 2 ≤ τ * S * Nr := by nlinarith
  have habs := abs_add_three ((κ - S) * J * Sφ) (S * (J - (1 - 2 * η) * Nr) * Sφ)
    (S * ((1 - 2 * η) * Nr) * (Sφ - ck))
  have e1 : τ * S * (2 * Nr) * 2 = 4 * (τ * S * Nr) := by ring
  have e3 : S * Nr * τ = τ * S * Nr := by ring
  linarith

/-- The five error terms are small against `τ S N`. -/
theorem err_sum (Lg S cS τ C₀ Nr P35 : ℝ) (hL : 0 < Lg) (hS : 0 < S) (hcS : cS ≤ S)
    (hτ : 0 < τ) (hN : 0 < Nr) (_hP : 0 ≤ P35)
    (s1 : P35 ≤ τ * cS * Nr) (s2 : 1 * Lg ^ (-(9 : ℝ)) ≤ τ * cS)
    (s3 : 9 * C₀ * Lg ^ (-(17 : ℝ)) ≤ τ * cS) (s4 : P35 ≤ τ / 2 * Nr)
    (s5 : 18 * C₀ * Lg ^ (-(18 : ℝ)) ≤ τ) :
    P35 + Lg * (Nr * Lg ^ (-(10 : ℝ))) + Lg * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) + 2 * S * P35 +
        2 * S * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) ≤ 5 * (τ * S * Nr) := by
  have hLpow9 : Lg * Lg ^ (-(10 : ℝ)) = Lg ^ (-(9 : ℝ)) := by
    rw [show (-(9 : ℝ)) = 1 + (-(10 : ℝ)) by norm_num, Real.rpow_add hL, Real.rpow_one]
  have hLpow17 : Lg * Lg ^ (-(18 : ℝ)) = Lg ^ (-(17 : ℝ)) := by
    rw [show (-(17 : ℝ)) = 1 + (-(18 : ℝ)) by norm_num, Real.rpow_add hL, Real.rpow_one]
  have hcSle : τ * cS * Nr ≤ τ * S * Nr :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcS hτ.le) hN.le
  have a1 : P35 ≤ τ * S * Nr := le_trans s1 hcSle
  have a2 : Lg * (Nr * Lg ^ (-(10 : ℝ))) ≤ τ * S * Nr := by
    have h2 : Lg * (Nr * Lg ^ (-(10 : ℝ))) = Lg ^ (-(9 : ℝ)) * Nr := by
      rw [← hLpow9]; ring
    rw [h2]
    rw [one_mul] at s2
    exact le_trans (mul_le_mul_of_nonneg_right s2 hN.le) hcSle
  have a3 : Lg * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) ≤ τ * S * Nr := by
    have h2 : Lg * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) = 9 * C₀ * Lg ^ (-(17 : ℝ)) * Nr := by
      rw [← hLpow17]; ring
    rw [h2]
    exact le_trans (mul_le_mul_of_nonneg_right s3 hN.le) hcSle
  have h2S : (0 : ℝ) ≤ 2 * S := by linarith
  have a4 : 2 * S * P35 ≤ τ * S * Nr := by
    have h2 : 2 * S * P35 ≤ 2 * S * (τ / 2 * Nr) := mul_le_mul_of_nonneg_left s4 h2S
    have h3 : 2 * S * (τ / 2 * Nr) = τ * S * Nr := by ring
    linarith
  have a5 : 2 * S * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) ≤ τ * S * Nr := by
    have h2 : 2 * S * (9 * C₀ * Nr * Lg ^ (-(18 : ℝ))) =
        S * Nr * (18 * C₀ * Lg ^ (-(18 : ℝ))) := by ring
    rw [h2]
    have h3 : S * Nr * (18 * C₀ * Lg ^ (-(18 : ℝ))) ≤ S * Nr * τ :=
      mul_le_mul_of_nonneg_left s5 (mul_nonneg hS.le hN.le)
    have h4 : S * Nr * τ = τ * S * Nr := by ring
    linarith
  linarith

/-- The last step: middle range, ends, and the choice of the parameters. -/
theorem final_combine (Tm Te ck S Nr δ τ η CE : ℝ) (hS : 0 < S) (hN : 0 < Nr)
    (hck : 0 < ck) (hck1 : ck ≤ 1) (hδ : 0 < δ) (hη : 0 < η) (hCE : 0 < CE)
    (hmid : |Tm - (1 - 2 * η) * ck * S * Nr| ≤ 11 * (τ * S * Nr)) (hTe0 : 0 ≤ Te)
    (hTe : Te ≤ CE * η * Nr * S) (hηb : (CE + 2) * η ≤ δ * ck / 4) (hτb : τ ≤ δ * ck / 40) :
    |Tm + Te - ck * S * Nr| ≤ δ * (ck * S * Nr) := by
  have hP : 0 < S * Nr := mul_pos hS hN
  have h1 : τ * (S * Nr) ≤ δ * ck / 40 * (S * Nr) := mul_le_mul_of_nonneg_right hτb hP.le
  have h2 : (CE + 2) * η * (S * Nr) ≤ δ * ck / 4 * (S * Nr) :=
    mul_le_mul_of_nonneg_right hηb hP.le
  have h3 : η * ck * (S * Nr) ≤ η * (S * Nr) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη.le hck1) hP.le
  have h4 : 0 ≤ η * ck * (S * Nr) := by positivity
  have h5 : 0 ≤ CE * η * (S * Nr) := by positivity
  have h6 : 0 ≤ η * (S * Nr) := by positivity
  have h7 : 0 ≤ δ * ck * (S * Nr) := by positivity
  have hb := abs_le.mp hmid
  rw [abs_le]
  constructor
  · nlinarith [hb.1, h1, h2, h3, h4, h5, h6, h7]
  · nlinarith [hb.2, h1, h2, h3, h4, h5, h6, h7]

theorem log_gt_one_of_three_le (N : ℕ) (h3 : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  have h1 : Real.exp 1 < (N : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at this

theorem abs_le_two_mul_of_close (κ S τ : ℝ) (hS : 0 < S) (hτ1 : τ ≤ 1)
    (h : |κ - S| ≤ τ * S) : |κ| ≤ 2 * S := by
  have h1 : |κ| ≤ |κ - S| + |S| := by
    have := abs_add_le (κ - S) S
    simpa using this
  rw [abs_of_pos hS] at h1
  nlinarith

theorem abs_le_two_of_close (x c τ : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hτ1 : τ ≤ 1)
    (h : |x - c| ≤ τ) : |x| ≤ 2 := by
  have h1 : |x| ≤ |x - c| + |c| := by
    have := abs_add_le (x - c) c
    simpa using this
  rw [abs_of_pos hc0] at h1
  linarith

theorem J_le_two_mul (J η Nr : ℝ) (hη : 0 < η) (hN : 3 ≤ Nr)
    (hJ : |J - (1 - 2 * η) * Nr| ≤ 1) : J ≤ 2 * Nr := by
  have h1 := (abs_le.mp hJ).2
  have h2 : 0 < η * Nr := mul_pos hη (by linarith)
  nlinarith

/-- The function `Fc` is supported in the middle range. -/
theorem Fc_support (ε η : ℝ) (N k : ℕ) (hvN : v0 η N < N)
    (hV0u : V0 N < ((u0 η N : ℕ) : ℝ)) (c : ℕ → ℂ) (v : ℕ) (hv : Fc ε η N k c v ≠ 0) :
    V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ) := by
  unfold Fc at hv
  by_cases hcond : u0 η N ≤ v ∧ v ≤ v0 η N
  · constructor
    · have : ((u0 η N : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hcond.1
      linarith
    · have : v ≤ N := le_trans hcond.2 hvN.le
      exact_mod_cast this
  · rw [ite_eq_right hcond] at hv
    exact absurd rfl hv

/-- The asymptotic inequality at one large `N`, from all the inputs at that `N`. -/
theorem core_at (ε η δ τ CE C₀ cS : ℝ) (N k : ℕ) (hE : Even N) (h3 : 3 ≤ N)
    (hδ : 0 < δ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCE : 0 < CE)
    (hηb : (CE + 2) * η ≤ δ * (Real.log 2) ^ k / 4) (hτb : τ ≤ δ * (Real.log 2) ^ k / 40)
    (hG : AGood ε N k) (hcS : 0 < cS) (hScS : cS ≤ SN N)
    (hκS : |kappa N - SN N| ≤ τ * SN N)
    (hSφ : |∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ) - (Real.log 2) ^ k| ≤ τ)
    (hvN : v0 η N < N) (hV0u : V0 N < ((u0 η N : ℕ) : ℝ))
    (hJ : |((v0 η N + 1 - u0 η N : ℕ) : ℝ) - (1 - 2 * η) * (N : ℝ)| ≤ 1)
    (e1 : ‖((Tmid ε η N k : ℝ) : ℂ) -
        ((Vn ε N k * Real.log (N : ℝ) : ℝ) : ℂ) * Phi N (Fc ε η N k (c1 N))‖ ≤
      (N : ℝ) ^ ((3 : ℝ) / 5))
    (e2 : ‖(T1 N (Fc ε η N k (c1 N)) - T2 N (Fc ε η N k (c1 N))) -
        ((kappa N / Real.log (N : ℝ) : ℝ) : ℂ) *
          (T1 N (Fc ε η N k (c2 N)) - T2 N (Fc ε η N k (c2 N)))‖ ≤
      (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)))
    (e3 : ‖T3 N (Fc ε η N k (c1 N))‖ ≤ 9 * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(18 : ℝ)))
    (e4 : ‖Phi N (Fc ε η N k (c2 N)) -
        (((1 / Vn ε N k) * ((v0 η N + 1 - u0 η N : ℕ) : ℝ) *
          ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ) : ℝ) : ℂ)‖ ≤
      (N : ℝ) ^ ((3 : ℝ) / 5))
    (e5 : ‖T3 N (Fc ε η N k (c2 N))‖ ≤ 9 * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(18 : ℝ)))
    (hTe : Tedge ε η N k ≤ CE * η * (N : ℝ) * SN N)
    (s1 : (N : ℝ) ^ ((3 : ℝ) / 5) ≤ τ * cS * (N : ℝ))
    (s2 : 1 * Real.log (N : ℝ) ^ (-(9 : ℝ)) ≤ τ * cS)
    (s3 : 9 * C₀ * Real.log (N : ℝ) ^ (-(17 : ℝ)) ≤ τ * cS)
    (s4 : (N : ℝ) ^ ((3 : ℝ) / 5) ≤ τ / 2 * (N : ℝ))
    (s5 : 18 * C₀ * Real.log (N : ℝ) ^ (-(18 : ℝ)) ≤ τ)
    (hN2τ : 2 ≤ τ * (N : ℝ)) :
    |Tfull ε N k - (Real.log 2) ^ k * SN N * (N : ℝ)| ≤
      δ * ((Real.log 2) ^ k * SN N * (N : ℝ)) := by
  have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) h3r
  have hL : 0 < Real.log (N : ℝ) := lt_trans one_pos (log_gt_one_of_three_le N h3)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hckpos : 0 < (Real.log 2) ^ k := pow_pos hlog2 k
  have hck1 : (Real.log 2) ^ k ≤ 1 := pow_le_one₀ hlog2.le hlog2le
  have hVpos : 0 < Vn ε N k := lt_of_lt_of_le (pow_pos (by norm_num) k) hG.V_lo
  have hSpos : 0 < SN N := lt_of_lt_of_le hcS hScS
  have hκabs : |kappa N| ≤ 2 * SN N :=
    abs_le_two_mul_of_close (kappa N) (SN N) τ hSpos hτ1 hκS
  have hSφabs : |∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ)| ≤ 2 :=
    abs_le_two_of_close _ _ τ hckpos hck1 hτ1 hSφ
  have hJ0 : (0 : ℝ) ≤ ((v0 η N + 1 - u0 η N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hJle : ((v0 η N + 1 - u0 η N : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
    J_le_two_mul _ η (N : ℝ) hη h3r hJ
  have hΦA₁ : Phi N (Fc ε η N k (c1 N)) =
      (T1 N (Fc ε η N k (c1 N)) - T2 N (Fc ε η N k (c1 N))) + T3 N (Fc ε η N k (c1 N)) :=
    vaughan_identity N h3 hE (Fc ε η N k (c1 N)) (Fc_support ε η N k hvN hV0u (c1 N))
  have hΦA₂ : Phi N (Fc ε η N k (c2 N)) =
      (T1 N (Fc ε η N k (c2 N)) - T2 N (Fc ε η N k (c2 N))) + T3 N (Fc ε η N k (c2 N)) :=
    vaughan_identity N h3 hE (Fc ε η N k (c2 N)) (Fc_support ε η N k hvN hV0u (c2 N))
  have hmid1 := mid_core (Vn ε N k) (Real.log (N : ℝ)) (kappa N) (SN N)
    ((v0 η N + 1 - u0 η N : ℕ) : ℝ) (∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ))
    (Tmid ε η N k) _ _ _ _ _ _ _ _ _ _ _ hVpos hG.V_hi hL hSpos hκabs hΦA₁ hΦA₂ e1 e2 e3 e4 e5
  have herr := err_sum (Real.log (N : ℝ)) (SN N) cS τ C₀ (N : ℝ) ((N : ℝ) ^ ((3 : ℝ) / 5))
    hL hSpos hScS hτ hNpos (Real.rpow_nonneg hNpos.le _) s1 s2 s3 s4 s5
  have hmid2 := mid_main (kappa N) (SN N) ((v0 η N + 1 - u0 η N : ℕ) : ℝ)
    (∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ)) ((Real.log 2) ^ k) τ η (N : ℝ)
    hSpos hκS hSφ hSφabs hJ0 hJ hJle hη hη4 hNpos hτ hN2τ
  have hmid : |Tmid ε η N k - (1 - 2 * η) * (Real.log 2) ^ k * SN N * (N : ℝ)| ≤
      11 * (τ * SN N * (N : ℝ)) := by
    have h := abs_sub_le (Tmid ε η N k)
      (kappa N * ((v0 η N + 1 - u0 η N : ℕ) : ℝ) *
        ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ))
      ((1 - 2 * η) * (Real.log 2) ^ k * SN N * (N : ℝ))
    linarith only [h, hmid1, herr, hmid2]
  rw [Tfull_split ε η N k]
  exact final_combine (Tmid ε η N k) (Tedge ε η N k) ((Real.log 2) ^ k) (SN N) (N : ℝ) δ τ η CE
    hSpos hNpos hckpos hck1 hδ hη hCE hmid (Tedge_nonneg ε η N k) hTe hηb hτb

/-- The asymptotic formula in the conventions of `KC.Defs`. -/
theorem core (hZ : ZeroFree) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |Tfull ε N k - (Real.log 2) ^ k * SN N * (N : ℝ)| ≤
        δ * ((Real.log 2) ^ k * SN N * (N : ℝ)) := by
  obtain ⟨k₀, hk₀1, hk₀⟩ := typeII_apply hZ ε hε hε2
  refine ⟨k₀, fun k hk δ hδ => ?_⟩
  have hk1 : 1 ≤ k := le_trans hk₀1 hk
  obtain ⟨cS, hcS, hSN⟩ := SN_lower
  obtain ⟨CE, hCE, hedge⟩ := edge_bound ε k
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hckpos : 0 < (Real.log 2) ^ k := pow_pos hlog2 k
  have hCE2 : 0 < 4 * (CE + 2) := by linarith
  have hη : 0 < min (1 / 4) (δ * (Real.log 2) ^ k / (4 * (CE + 2))) :=
    lt_min (by norm_num) (div_pos (mul_pos hδ hckpos) hCE2)
  have hη4 : min (1 / 4) (δ * (Real.log 2) ^ k / (4 * (CE + 2))) ≤ 1 / 4 := min_le_left _ _
  have hηb : (CE + 2) * min (1 / 4) (δ * (Real.log 2) ^ k / (4 * (CE + 2))) ≤
      δ * (Real.log 2) ^ k / 4 := by
    have h1 : min (1 / 4) (δ * (Real.log 2) ^ k / (4 * (CE + 2))) ≤
        δ * (Real.log 2) ^ k / (4 * (CE + 2)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ CE + 2)
    have h3 : (CE + 2) * (δ * (Real.log 2) ^ k / (4 * (CE + 2))) = δ * (Real.log 2) ^ k / 4 := by
      field_simp
    linarith
  have hτ : 0 < min (δ * (Real.log 2) ^ k / 40) 1 := lt_min (by positivity) (by norm_num)
  have hτ1 : min (δ * (Real.log 2) ^ k / 40) 1 ≤ 1 := min_le_right _ _
  have hτb : min (δ * (Real.log 2) ^ k / 40) 1 ≤ δ * (Real.log 2) ^ k / 40 := min_le_left _ _
  generalize min (1 / 4) (δ * (Real.log 2) ^ k / (4 * (CE + 2))) = η at hη hη4 hηb
  generalize min (δ * (Real.log 2) ^ k / 40) 1 = τ at hτ hτ1 hτb
  obtain ⟨C₀, hC₀, N₁, hH⟩ := hk₀ k hk η hη hη4
  obtain ⟨N₂, hT3⟩ := typeII_bound ε k η hη hη4 C₀ hC₀ N₁ hH
  obtain ⟨N₃, hTI⟩ := typeI_main ε hε k η hη hη4
  obtain ⟨N₄, hA⟩ := aGood_eventually hZ ε hε hε2 k hk1
  obtain ⟨N₅, hκ⟩ := kappa_close τ hτ
  obtain ⟨N₆, hφ⟩ := sum_inv_totient hZ ε hε hε2 k hk1 τ hτ
  obtain ⟨N₇, hedgeN⟩ := hedge η hη hη4
  obtain ⟨N₈, hΦ2⟩ := phi2_eval ε k η hη hη4
  obtain ⟨N₉, hlink⟩ := link ε k η hη hη4
  obtain ⟨N₁₀, hbasic⟩ := basic_large η hη hη4
  obtain ⟨M₁, hM₁⟩ := eventually_pow_le (τ * cS) (by positivity)
  obtain ⟨M₂, hM₂⟩ := eventually_log_rpow_neg_le 1 9 (τ * cS) (by norm_num) (by positivity)
  obtain ⟨M₃, hM₃⟩ := eventually_log_rpow_neg_le (9 * C₀) 17 (τ * cS) (by norm_num)
    (by positivity)
  obtain ⟨M₄, hM₄⟩ := eventually_pow_le (τ / 2) (by positivity)
  obtain ⟨M₅, hM₅⟩ := eventually_log_rpow_neg_le (18 * C₀) 18 τ (by norm_num) hτ
  refine ⟨N₂ + N₃ + N₄ + N₅ + N₆ + N₇ + N₈ + N₉ + N₁₀ + M₁ + M₂ + M₃ + M₄ + M₅ +
    (Nat.ceil (2 / τ) + 1), fun N hN hE => ?_⟩
  have hN₂ : N₂ ≤ N := by omega
  have hN₃ : N₃ ≤ N := by omega
  have hN₄ : N₄ ≤ N := by omega
  have hN₅ : N₅ ≤ N := by omega
  have hN₆ : N₆ ≤ N := by omega
  have hN₇ : N₇ ≤ N := by omega
  have hN₈ : N₈ ≤ N := by omega
  have hN₉ : N₉ ≤ N := by omega
  have hN₁₀ : N₁₀ ≤ N := by omega
  have hNM₁ : M₁ ≤ N := by omega
  have hNM₂ : M₂ ≤ N := by omega
  have hNM₃ : M₃ ≤ N := by omega
  have hNM₄ : M₄ ≤ N := by omega
  have hNM₅ : M₅ ≤ N := by omega
  have hNτ : Nat.ceil (2 / τ) + 1 ≤ N := by omega
  obtain ⟨h3, _, hvN, hV0u, hJ⟩ := hbasic N hN₁₀
  have hG : AGood ε N k := hA N hN₄ hE
  have hN2τ : 2 ≤ τ * (N : ℝ) := by
    have h1 : 2 / τ ≤ (Nat.ceil (2 / τ) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 / τ) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hNτ
    have h3' : 2 / τ ≤ (N : ℝ) := by linarith
    have := (div_le_iff₀ hτ).mp h3'
    linarith
  exact core_at ε η δ τ CE C₀ cS N k hE h3 hδ hη hη4 hτ hτ1 hCE hηb hτb hG hcS (hSN N)
    (hκ N hN₅ hE) (hφ N hN₆ hE) hvN hV0u hJ (hlink N hN₉ hE hG) (hTI N hN₃ hE hG)
    (hT3 N hN₂ hE hG (c1 N) (c1_norm_le N) (c1_coprime N)) (hΦ2 N hN₈ hE hG)
    (hT3 N hN₂ hE hG (c2 N) (c2_norm_le N) (c2_coprime N)) (hedgeN N hN₇ hE hG)
    (hM₁ N hNM₁) (hM₂ N hNM₂) (hM₃ N hNM₃) (hM₄ N hNM₄) (hM₅ N hNM₅) hN2τ

end KcThm12
