import Mathlib
import Main
import Conjectures.Goldbach.FourthEnergy
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.A
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.B
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompArithAndSieve

namespace KcProgComp

open Finset Real Complex
open scoped BigOperators Classical

/-! ### Part 4: Single-class AP weight `gAP` and Fourier shift identity -/

/-- Centered AP prime weight along `t = c + j * D` for `t ∈ [1, x]`. -/
noncomputable def gAP (D c x : ℕ) (j : ℕ) : ℝ :=
  if 1 ≤ c + j * D ∧ c + j * D ≤ x then KcSPC.w (c + j * D) - KcSPC.kap D else 0

/-- Count of indices `j ≥ 0` with `c + j * D ≤ x` (when `1 ≤ c`). -/
def J_AP (D c x : ℕ) : ℕ :=
  if x < c then 0 else (x - c) / D + 1

lemma gAP_eq_zero_of_gt (D c x j : ℕ) (hD : 1 ≤ D) (hj : x / D < j) :
    gAP D c x j = 0 := by
  unfold gAP
  have h1 : x < j * D := by
    have hlt := Nat.lt_div_mul_add (a := x) (by omega : 0 < D)
    have hle : (x / D + 1) * D ≤ j * D := Nat.mul_le_mul_right D hj
    rw [add_mul, one_mul] at hle
    omega
  rw [if_neg (by omega)]

lemma mem_range_J_AP_iff (D c x j : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c) :
    (1 ≤ c + j * D ∧ c + j * D ≤ x) ↔ j < J_AP D c x := by
  unfold J_AP
  split_ifs with hxc
  · simp only [Nat.not_lt_zero, iff_false, not_and, not_le]; intro _; omega
  · have hcx : c ≤ x := by omega
    constructor
    · rintro ⟨_, hle⟩
      have h1 : j * D ≤ x - c := by omega
      have h2 : j ≤ (x - c) / D := (Nat.le_div_iff_mul_le (by omega)).mpr h1
      omega
    · intro hlt
      have h1 : j ≤ (x - c) / D := by omega
      have h2 : j * D ≤ x - c := (Nat.le_div_iff_mul_le (by omega)).mp h1
      omega

lemma J_AP_le_div_add_one (D c x : ℕ) : J_AP D c x ≤ x / D + 1 := by
  unfold J_AP
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le x c)) 1

lemma gAP_abs_le (D c x j : ℕ) (hD : 1 ≤ D) (hx : 1 ≤ x) :
    |gAP D c x j| ≤ Real.log (x : ℝ) + (D : ℝ) := by
  unfold gAP
  split_ifs with h
  · have hw0 : 0 ≤ KcSPC.w (c + j * D) := KcSPC.sieve_w_nonneg _
    have hw1 : KcSPC.w (c + j * D) ≤ Real.log (x : ℝ) :=
      (KcSPC.sieve_w_le_log _).trans
        (Real.log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2))
    have hk0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
    have hk1 : KcSPC.kap D ≤ (D : ℝ) := by
      unfold KcSPC.kap
      exact div_le_self (Nat.cast_nonneg D) (by exact_mod_cast Nat.totient_pos.mpr hD)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · rw [abs_zero]
    have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
    positivity

lemma eF_nat_mul_div_orth (V : ℕ) (hV : 0 < V) (k : ℤ) :
    ∑ u ∈ Finset.range V, KcSPC.eF ((k : ℝ) * (u : ℝ) / (V : ℝ)) =
      if (V : ℤ) ∣ k then (V : ℂ) else 0 := by
  have hVR : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hstep : ∀ u : ℕ, KcSPC.eF ((k : ℝ) * (u : ℝ) / (V : ℝ)) =
      (KcSPC.eF ((k : ℝ) / (V : ℝ))) ^ u := by
    intro u; unfold KcSPC.eF; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hstep]
  split_ifs with hdiv
  · rcases hdiv with ⟨m, hm⟩
    have h1 : KcSPC.eF ((k : ℝ) / (V : ℝ)) = 1 := by
      have hk : (k : ℝ) / (V : ℝ) = (m : ℝ) := by
        have : (k : ℝ) = (V : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [this, mul_div_cancel_left₀ _ hVR]
      rw [hk]; exact KcSPC.major_eF_int m
    simp [h1]
  · have hne : KcSPC.eF ((k : ℝ) / (V : ℝ)) ≠ 1 := by
      intro h1
      unfold KcSPC.eF at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hre : 2 * Real.pi * ((k : ℝ) / (V : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        have hmul : (((2 * Real.pi * ((k : ℝ) / (V : ℝ)) : ℝ) : ℂ)) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          simpa [mul_assoc, mul_comm, mul_left_comm] using hm
        exact Complex.ofReal_injective hmul
      have hkv : (k : ℝ) / (V : ℝ) = (m : ℝ) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith
      have hkm : (k : ℝ) = (V : ℝ) * (m : ℝ) := (div_eq_iff hVR).mp hkv |>.trans (mul_comm _ _)
      have hkz : k = (V : ℤ) * m := by exact_mod_cast hkm
      exact hdiv ⟨m, hkz⟩
    rw [geom_sum_eq hne]
    have hpow : KcSPC.eF ((k : ℝ) / (V : ℝ)) ^ V = 1 := by
      rw [← hstep V]
      have : (k : ℝ) * (V : ℝ) / (V : ℝ) = (k : ℝ) := mul_div_cancel_right₀ _ hVR
      rw [this]; exact KcSPC.major_eF_int k
    rw [hpow, sub_self, zero_div]

lemma sum_range_eF_eq (J : ℕ) (β : ℝ) :
    ∑ j ∈ Finset.range J, KcSPC.eF ((j : ℝ) * β) = KcSPC.eF (-β) * KcSPC.Kf J β := by
  rw [KcSPC.major_Kf_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← KcSPC.major_eF_add]
  congr 1; ring

lemma expo_gAP_prefix (D c x X : ℕ) (hD : 1 ≤ D) (hX : x / D ≤ X) (β : ℝ) :
    KcSPC.expo X (gAP D c x) β = KcSPC.expo (x / D) (gAP D c x) β := by
  unfold KcSPC.expo
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [gAP_eq_zero_of_gt D c x j hD (by omega)]
  simp

lemma expo_gAP_split (D c x X : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c) (hX : x / D ≤ X) (β : ℝ) :
    KcSPC.expo X (gAP D c x) β =
      (∑ j ∈ Finset.range (J_AP D c x), (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * β)) -
      (KcSPC.kap D : ℂ) * (KcSPC.eF (-β) * KcSPC.Kf (J_AP D c x) β) := by
  rw [← sum_range_eF_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold KcSPC.expo
  have hsub : Finset.range (J_AP D c x) ⊆ Finset.range (X + 1) :=
    Finset.range_mono (le_trans (J_AP_le_div_add_one D c x) (by omega))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hcond : 1 ≤ c + j * D ∧ c + j * D ≤ x :=
      (mem_range_J_AP_iff D c x j hD hc1).mpr (Finset.mem_range.mp hj)
    simp only [gAP, hcond, and_self, ↓reduceIte, Complex.ofReal_sub]
    ring
  · intro j _ hj
    have hnot : ¬ (1 ≤ c + j * D ∧ c + j * D ≤ x) := by
      rw [mem_range_J_AP_iff D c x j hD hc1]
      exact fun h => hj (Finset.mem_range.mpr h)
    simp [gAP, hnot]

/-- Exact Fourier shift formula expressing the AP prime exponential sum as an average of full prime sums. -/
lemma prime_gAP_fourier_shift (D c x : ℕ) (hD : 1 ≤ D) (hc1 : 1 ≤ c) (hcD : c < D) (β : ℝ) :
    ∑ j ∈ Finset.range (J_AP D c x), (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * β) =
      KcSPC.eF (- ((c : ℝ) * β / (D : ℝ))) * (1 / (D : ℂ)) *
        ∑ u ∈ Finset.range D, KcSPC.eF (- (((c * u : ℕ) : ℝ) / (D : ℝ))) *
          (∑ k ∈ Finset.range (x + 1),
            (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ)))) := by
  have hDpos : 0 < D := by omega
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (x + 1),
      ∑ u ∈ Finset.range D,
        KcSPC.eF (-((c : ℝ) * β / (D : ℝ))) * (1 / (D : ℂ)) *
          (KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
            ((KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))) =
      if k % D = c then (KcSPC.w k : ℂ) * KcSPC.eF ((((k : ℤ) - (c : ℤ) : ℤ) : ℝ) * β / (D : ℝ)) else 0 := by
    intro k _
    have hfac : ∀ u ∈ Finset.range D,
        KcSPC.eF (-((c : ℝ) * β / (D : ℝ))) * (1 / (D : ℂ)) *
          (KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
            ((KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))) =
        ((1 / (D : ℂ)) * (KcSPC.w k : ℂ) * KcSPC.eF ((((k : ℤ) - (c : ℤ) : ℤ) : ℝ) * β / (D : ℝ))) *
          KcSPC.eF ((((k : ℤ) - (c : ℤ) : ℤ) : ℝ) * (u : ℝ) / (D : ℝ)) := by
      intro u _
      have he : KcSPC.eF (-((c : ℝ) * β / (D : ℝ))) *
          (KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ)))) =
          KcSPC.eF ((((k : ℤ) - (c : ℤ) : ℤ) : ℝ) * β / (D : ℝ)) *
            KcSPC.eF ((((k : ℤ) - (c : ℤ) : ℤ) : ℝ) * (u : ℝ) / (D : ℝ)) := by
        rw [← KcSPC.major_eF_add, ← KcSPC.major_eF_add, ← KcSPC.major_eF_add]
        congr 1; push_cast; ring
      calc KcSPC.eF (-((c : ℝ) * β / (D : ℝ))) * (1 / (D : ℂ)) *
              (KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
                ((KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ)))))
          = (1 / (D : ℂ)) * (KcSPC.w k : ℂ) *
              (KcSPC.eF (-((c : ℝ) * β / (D : ℝ))) *
                (KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
                  KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))) := by ring
        _ = _ := by rw [he]; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, eF_nat_mul_div_orth D hDpos ((k : ℤ) - (c : ℤ))]
    have hdiv_iff : (D : ℤ) ∣ (k : ℤ) - (c : ℤ) ↔ k % D = c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
      have : NeZero D := ⟨hDpos.ne'⟩
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hcD] at hv
      · intro h
        rw [← ZMod.natCast_mod k D, h]
    rw [if_congr hdiv_iff rfl rfl]
    split_ifs
    · field_simp [hDC]
    · simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => c + j * D) ?_ ?_ ?_ ?_
  · intro j hj
    have hcond := (mem_range_J_AP_iff D c x j hD hc1).mpr (Finset.mem_range.mp hj)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcD]
  · intro j1 _ j2 _ heq
    have : j1 * D = j2 * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hDpos this
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hdm : D * (k / D) + k % D = k := Nat.div_add_mod k D
    rw [hk.2] at hdm
    have hkeq : c + (k / D) * D = k := by nlinarith
    refine ⟨k / D, ?_, hkeq⟩
    rw [Finset.mem_range, ← mem_range_J_AP_iff D c x (k / D) hD hc1, hkeq]
    omega
  · intro j _
    congr 2
    have hsub : ((((c + j * D : ℕ) : ℤ) - (c : ℤ) : ℤ) : ℝ) = (j : ℝ) * (D : ℝ) := by
      push_cast; ring
    rw [hsub]
    field_simp [hDR]

/-! ### Part 5: Asymptotics & Minor-arc sup bound for `gAP` -/

/-- Asymptotic domination helper: `K * (log x)^P ≤ √x` eventually. -/
lemma ev_polylog_le_sqrt (K : ℝ) (P : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ P ≤ Real.sqrt x := by
  have h1 := isLittleO_log_rpow_rpow_atTop (P : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hC : 0 < 1 / (max K 1) := by positivity
  filter_upwards [h1.bound hC, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hx
  have hK1 : K ≤ max K 1 := le_max_left _ _
  have hmax_pos : (0 : ℝ) < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left hx hmax_pos.le
  rw [show max K 1 * (1 / max K 1 * Real.sqrt x) = Real.sqrt x by field_simp [hmax_pos.ne']] at hmul
  exact (mul_le_mul_of_nonneg_right hK1 (pow_nonneg hlog0 P)).trans hmul

/-- Purely natural-number polylog parameters (avoids `Nat.ceil` unfolding in tactics). -/
def KmN (A_nat : ℕ) : ℕ := 4 * A_nat + 14

def B0N (A_nat : ℕ) : ℕ := 2 * KmN A_nat + 16

def Q_AP (A_nat x : ℕ) : ℕ := (Nat.log 2 (x + 2)) ^ B0N A_nat

lemma Q_AP_le_pow (A_nat x : ℕ) (hx : 16 ≤ x) :
    (Q_AP A_nat x : ℝ) ≤ (4 * Real.log (x : ℝ)) ^ B0N A_nat := by
  have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hk : ((Nat.log 2 (x + 2) : ℕ) : ℝ) ≤ 4 * Real.log (x : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (x + 2) ≤ (x : ℝ) + 2 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog1 : ((Nat.log 2 (x + 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((x : ℝ) + 2) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2' : Real.log ((x : ℝ) + 2) ≤ 2 * Real.log (x : ℝ) := by
      have h1 : Real.log ((x : ℝ) + 2) ≤ Real.log ((x : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hl2 := Real.log_two_gt_d9
    have hk0 : (0 : ℝ) ≤ (Nat.log 2 (x + 2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  dsimp [Q_AP]; push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk (B0N A_nat)

set_option maxHeartbeats 800000 in
/-- Minor-arc sup bound for `expo (x / D) (gAP D c x) β` under `(D : ℝ) ≤ (2 * log x) ^ A_nat`. -/
lemma minor_sup_gAP (A_nat : ℕ) (hA : 1 ≤ A_nat) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      ∀ D c : ℕ, 2 ≤ D → (D : ℝ) ≤ (2 * Real.log (x : ℝ)) ^ A_nat → 1 ≤ c → c < D →
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q_AP A_nat x ∧ a ≤ q ∧ Nat.Coprime a q ∧
            |β - (a : ℝ) / (q : ℝ)| ≤ (Q_AP A_nat x : ℝ) / ((q : ℝ) * ((x / D : ℕ) : ℝ))) →
        ‖KcSPC.expo (x / D) (gAP D c x) β‖ ≤
          (3 * (2 : ℝ) ^ A_nat) * ((x / D : ℕ) : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
  set Km := KmN A_nat
  set B0 := B0N A_nat
  have hKm_pos : (0 : ℝ) < (Km : ℝ) := by exact_mod_cast (show 0 < Km by dsimp [Km, KmN]; omega)
  obtain ⟨N0, hN0⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving (Km : ℝ) hKm_pos
  have hev1 := ev_polylog_le_sqrt (4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0) (A_nat + B0 + 4)
  have hL0_def : ∃ X1 : ℕ, 16 ≤ X1 ∧ N0 ≤ X1 ∧
      ∀ x : ℕ, X1 ≤ x →
        4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0 + 4) ≤ Real.sqrt (x : ℝ) ∧
        2 ^ (Km + 1) ≤ Nat.log 2 (x + 2) := by
    obtain ⟨X_r, hXr⟩ := Filter.eventually_atTop.mp hev1
    refine ⟨max (max (Nat.ceil X_r) 16) (max N0 (2 ^ (2 ^ (Km + 1)))),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
    intro x hx
    have hxXr : X_r ≤ (x : ℝ) := (Nat.le_ceil X_r).trans
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
    have hxpow : 2 ^ (2 ^ (Km + 1)) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    exact ⟨hXr (x : ℝ) hxXr, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
  obtain ⟨X1, hX1_16, hX1_N0, hX1⟩ := hL0_def
  refine ⟨X1, hX1_16, ?_⟩
  intro x hx D c hD2 hDL hc1 hcD β hβ hnot
  obtain ⟨hsqrt_bd, hL_ge⟩ := hX1 x hx
  have hx16 : 16 ≤ x := le_trans hX1_16 hx
  have hxN0 : N0 ≤ x := le_trans hX1_N0 hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1 : 1 ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le hx0]
    have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx16
    linarith [Real.exp_one_lt_d9]
  have hDL' : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat := by
    rwa [mul_pow] at hDL
  set X := x / D
  set Q := Q_AP A_nat x
  have hQ_le_pow : (Q : ℝ) ≤ (4 * Real.log (x : ℝ)) ^ B0 := Q_AP_le_pow A_nat x hx16
  have hDQ_lt_x : 4 * (D : ℝ) * (Q : ℝ) < (x : ℝ) := by
    have h1 : 4 * (D : ℝ) * (Q : ℝ) ≤ 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0) := by
      calc 4 * (D : ℝ) * (Q : ℝ)
          ≤ 4 * ((2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat) * (4 * Real.log (x : ℝ)) ^ B0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hDL' (by norm_num)) hQ_le_pow (Nat.cast_nonneg Q) (by positivity)
        _ = 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0) := by rw [mul_pow, pow_add]; ring
    have hpow_le : (Real.log (x : ℝ)) ^ (A_nat + B0) ≤ (Real.log (x : ℝ)) ^ (A_nat + B0 + 4) :=
      pow_le_pow_right₀ hL1 (by omega)
    have h2 : 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0) ≤ Real.sqrt (x : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hsqrt_bd
    have hsqrt_lt : Real.sqrt (x : ℝ) < (x : ℝ) := by
      have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx16
      have hss := Real.mul_self_sqrt hx0.le
      nlinarith [Real.sqrt_pos.mpr hx0]
    linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hQ1_nat : 1 ≤ Q := by
    have hL2 : 2 ≤ Nat.log 2 (x + 2) := (KcSPC.minor_L x (by omega)).1
    dsimp [Q, Q_AP]; exact Nat.one_le_pow B0 _ (by omega)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1_nat
  have hQpos : (0 : ℝ) < Q := by linarith
  have hX_ge_Q : (Q : ℝ) < (X : ℝ) := by
    have hx_lt : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); nlinarith
      exact_mod_cast this
    nlinarith
  have hX1_pos : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hx_le_2DX : (x : ℝ) ≤ 2 * (D : ℝ) * (X : ℝ) := by
    have h1 : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); nlinarith
      exact_mod_cast this
    have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1_pos
    nlinarith
  have hDX_le_x : (D : ℝ) * (X : ℝ) ≤ (x : ℝ) := by
    have : X * D ≤ x := Nat.div_mul_le_self x D
    have : (X : ℝ) * (D : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
    linarith
  -- Step 1: Bound the prime exponential sum via `prime_gAP_fourier_shift` + `VinogradovPolylogMinorSaving`
  have hprime_u : ∀ u ∈ Finset.range D,
      ‖∑ k ∈ Finset.range (x + 1), (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ)))‖ ≤
        (x : ℝ) / (Real.log (x : ℝ)) ^ Km := by
    intro u hu
    have hu_lt : u < D := Finset.mem_range.mp hu
    set θ := (β + (u : ℝ)) / (D : ℝ)
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by have := hβ.1; positivity, ?_⟩
      rw [div_le_one hDpos]
      have hu_le : (u : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hu_lt
      linarith [hβ.2]
    have hS := (hN0 x hxN0 θ hθ_mem (by
      intro hmem
      simp only [Set.mem_ofPred_eq, Nat.ceil_natCast] at hmem
      rcases hmem with ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
      have hB0eq : 2 * Km + 16 = B0 := rfl
      rw [hB0eq] at hqQ hdist
      have hqQ' : q ≤ Q := hqQ
      have hdist' : |θ - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (x : ℝ)) := by
        simpa [Q, Q_AP] using hdist
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
      have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1_pos
      have hmulD : |(β + (u : ℝ)) - ((a * D : ℕ) : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (X : ℝ)) := by
        have heq1 : (β + (u : ℝ)) - ((a * D : ℕ) : ℝ) / (q : ℝ) = (D : ℝ) * (θ - (a : ℝ) / (q : ℝ)) := by
          dsimp [θ]; push_cast; field_simp [hDpos.ne', hqpos.ne']
        rw [heq1, abs_mul, abs_of_pos hDpos]
        have h1 : (D : ℝ) * |θ - (a : ℝ) / (q : ℝ)| ≤ (D : ℝ) * ((Q : ℝ) / ((q : ℝ) * (x : ℝ))) :=
          mul_le_mul_of_nonneg_left hdist' hDpos.le
        have h2 : (D : ℝ) * ((Q : ℝ) / ((q : ℝ) * (x : ℝ))) ≤ (Q : ℝ) / ((q : ℝ) * (X : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hl : (D : ℝ) * (Q : ℝ) * ((q : ℝ) * (X : ℝ)) = (Q : ℝ) * (q : ℝ) * ((D : ℝ) * (X : ℝ)) := by ring
          have hr : (Q : ℝ) * ((q : ℝ) * (x : ℝ)) = (Q : ℝ) * (q : ℝ) * (x : ℝ) := by ring
          rw [hl, hr]
          exact mul_le_mul_of_nonneg_left hDX_le_x (by positivity)
        exact h1.trans h2
      set num : ℤ := (a : ℤ) * (D : ℤ) - (u : ℤ) * (q : ℤ)
      have hnum_dist : |β - (num : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (X : ℝ)) := by
        have heq : β - (num : ℝ) / (q : ℝ) = (β + (u : ℝ)) - ((a * D : ℕ) : ℝ) / (q : ℝ) := by
          dsimp [num]; push_cast; field_simp [hqpos.ne']; ring
        rwa [heq]
      have hlt_invq : (Q : ℝ) / ((q : ℝ) * (X : ℝ)) < 1 / (q : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hqpos]
        nlinarith [hX_ge_Q]
      have hnum_nn : 0 ≤ num := by
        by_contra hneg
        have hle : (num : ℝ) ≤ -1 := by exact_mod_cast (show num ≤ -1 by omega)
        have h1 : 1 / (q : ℝ) ≤ β - (num : ℝ) / (q : ℝ) := by
          have : 1 / (q : ℝ) ≤ -((num : ℝ) / (q : ℝ)) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hqpos.le
          linarith [hβ.1]
        have h2 : 1 / (q : ℝ) ≤ |β - (num : ℝ) / (q : ℝ)| := h1.trans (le_abs_self _)
        linarith
      have hnum_leq : num ≤ (q : ℤ) := by
        by_contra hbig
        have hge : (q : ℝ) + 1 ≤ (num : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ num by omega)
        have h1 : 1 / (q : ℝ) ≤ (num : ℝ) / (q : ℝ) - β := by
          have : 1 + 1 / (q : ℝ) ≤ (num : ℝ) / (q : ℝ) := by
            rw [one_add_div hqpos.ne']
            exact div_le_div_of_nonneg_right hge hqpos.le
          linarith [hβ.2]
        have h2 : 1 / (q : ℝ) ≤ |β - (num : ℝ) / (q : ℝ)| := by
          rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
        linarith
      set an := num.toNat
      have han_eq : (an : ℤ) = num := Int.toNat_of_nonneg hnum_nn
      have han_le : an ≤ q := by omega
      set g := Nat.gcd an q
      have hg : 0 < g := Nat.gcd_pos_of_pos_right an (by omega)
      apply hnot
      refine ⟨q / g, an / g, Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right an q)) hg,
        le_trans (Nat.div_le_self q g) hqQ', Nat.div_le_div_right han_le,
        Nat.coprime_div_gcd_div_gcd hg, ?_⟩
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      have hrat : ((an / g : ℕ) : ℝ) / ((q / g : ℕ) : ℝ) = (num : ℝ) / (q : ℝ) := by
        rw [Nat.cast_div (Nat.gcd_dvd_left an q) hgR, Nat.cast_div (Nat.gcd_dvd_right an q) hgR,
          ← han_eq]; push_cast; field_simp [hgR, hqpos.ne']
      rw [hrat]
      refine hnum_dist.trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by
        have : 0 < q / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right an q)) hg
        positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q g) hXpos.le)).2
    have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
    have hrp : Real.log (x : ℝ) ^ (-(Km : ℝ)) = 1 / Real.log (x : ℝ) ^ Km := by
      rw [Real.rpow_neg hlogx_pos.le, Real.rpow_natCast, one_div]
    refine hS.trans (le_of_eq ?_)
    rw [hrp]; ring
  have hprime_bd : ‖∑ j ∈ Finset.range (J_AP D c x), (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * β)‖ ≤
      (2 * (2 : ℝ) ^ A_nat) * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
    rw [prime_gAP_fourier_shift D c x (by omega) hc1 hcD β, norm_mul, norm_mul,
      KcSPC.major_eF_norm, one_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le : ‖∑ u ∈ Finset.range D, KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
        (∑ k ∈ Finset.range (x + 1), (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))‖ ≤
        (D : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ Km) := by
      calc _ ≤ ∑ u ∈ Finset.range D, ‖KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
              (∑ k ∈ Finset.range (x + 1), (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _u ∈ Finset.range D, ((x : ℝ) / (Real.log (x : ℝ)) ^ Km) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [norm_mul, KcSPC.major_eF_norm, one_mul]
            exact hprime_u u hu
        _ = (D : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ Km) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep1 : 1 / (D : ℝ) * ‖∑ u ∈ Finset.range D, KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
          (∑ k ∈ Finset.range (x + 1), (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))‖ ≤
        (x : ℝ) / (Real.log (x : ℝ)) ^ Km := by
      calc 1 / (D : ℝ) * ‖∑ u ∈ Finset.range D, KcSPC.eF (-(((c * u : ℕ) : ℝ) / (D : ℝ))) *
              (∑ k ∈ Finset.range (x + 1), (KcSPC.w k : ℂ) * KcSPC.eF ((k : ℝ) * ((β + (u : ℝ)) / (D : ℝ))))‖
          ≤ 1 / (D : ℝ) * ((D : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ Km)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (x : ℝ) / (Real.log (x : ℝ)) ^ Km := by field_simp [hDpos.ne']
    refine hstep1.trans ?_
    have hKm_eq : (Real.log (x : ℝ)) ^ Km = (Real.log (x : ℝ)) ^ A_nat * (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
      rw [← pow_add]; congr 1; dsimp [Km, KmN]; omega
    have h1 : (x : ℝ) ≤ (2 * (2 : ℝ) ^ A_nat) * (X : ℝ) * (Real.log (x : ℝ)) ^ A_nat := by
      have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
      calc (x : ℝ) ≤ 2 * (D : ℝ) * (X : ℝ) := hx_le_2DX
        _ ≤ 2 * ((2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat) * (X : ℝ) := by gcongr
        _ = (2 * (2 : ℝ) ^ A_nat) * (X : ℝ) * (Real.log (x : ℝ)) ^ A_nat := by ring
    rw [hKm_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (x : ℝ) * (Real.log (x : ℝ)) ^ (3 * A_nat + 14)
        ≤ ((2 * (2 : ℝ) ^ A_nat) * (X : ℝ) * (Real.log (x : ℝ)) ^ A_nat) * (Real.log (x : ℝ)) ^ (3 * A_nat + 14) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 * (2 : ℝ) ^ A_nat) * (X : ℝ) * ((Real.log (x : ℝ)) ^ A_nat * (Real.log (x : ℝ)) ^ (3 * A_nat + 14)) := by ring
  -- Step 2: Bound the model geometric sum `kap D * eF(-β) * Kf (J_AP D c x) β`
  have hmodel_bd : ‖(KcSPC.kap D : ℂ) * (KcSPC.eF (-β) * KcSPC.Kf (J_AP D c x) β)‖ ≤
      (2 : ℝ) ^ A_nat * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
    have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
    have hkapD : KcSPC.kap D ≤ (D : ℝ) := by
      unfold KcSPC.kap
      exact div_le_self (Nat.cast_nonneg D) (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < D))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkap0,
      KcSPC.major_eF_norm, one_mul]
    have hdist := KcSPC.minor_dist X Q 1 β hX1_pos le_rfl hQ1_nat hβ hnot
    simp only [Nat.cast_one, one_mul] at hdist
    have hdist0 : 0 < OAI.Problem337.RealPhase.integerDistance β := lt_trans (by positivity) hdist
    have hKf_le : ‖KcSPC.Kf (J_AP D c x) β‖ ≤ (X : ℝ) / (2 * (Q : ℝ)) := by
      have hKf_eq : KcSPC.Kf (J_AP D c x) β = ∑ m ∈ Finset.Ico 1 (J_AP D c x + 1), KcSPC.eF ((m : ℝ) * β) := by
        unfold KcSPC.Kf; rw [Finset.Ico_add_one_right_eq_Icc]
      rw [hKf_eq]
      refine (KcSPC.minor_geo (J_AP D c x) β).trans ((KcSPC.minor_env (J_AP D c x) β hdist0).trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1_pos
      have hQlt : (Q : ℝ) < OAI.Problem337.RealPhase.integerDistance β * (X : ℝ) := (div_lt_iff₀ hXpos).mp hdist
      linarith
    have hQ_ge_pow : (Real.log (x : ℝ)) ^ Km ≤ (Q : ℝ) := by
      obtain ⟨hL2, hlogL⟩ := KcSPC.minor_L x (by omega)
      set L := Nat.log 2 (x + 2)
      have hpow_nat : (L + 1) ^ Km ≤ L ^ B0 := by
        calc (L + 1) ^ Km ≤ (2 * L) ^ Km := Nat.pow_le_pow_left (by omega) Km
          _ = 2 ^ Km * L ^ Km := by rw [mul_pow]
          _ ≤ 2 ^ (Km + 1) * L ^ Km := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ L * L ^ Km := Nat.mul_le_mul_right _ hL_ge
          _ = L ^ (Km + 1) := by rw [pow_succ']
          _ ≤ L ^ B0 := Nat.pow_le_pow_right (by omega) (by dsimp [B0, B0N]; omega)
      have hpowR : ((L : ℝ) + 1) ^ Km ≤ (L : ℝ) ^ B0 := by exact_mod_cast hpow_nat
      have h1 : (Real.log (x : ℝ)) ^ Km ≤ ((L : ℝ) + 1) ^ Km :=
        pow_le_pow_left₀ (by linarith) hlogL Km
      dsimp [Q, Q_AP]; push_cast
      exact h1.trans hpowR
    have hKm_eq : (Real.log (x : ℝ)) ^ Km = (Real.log (x : ℝ)) ^ A_nat * (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
      rw [← pow_add]; congr 1; dsimp [Km, KmN]; omega
    have hhalf : (X : ℝ) / (2 * (Q : ℝ)) ≤ (X : ℝ) / (Q : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg X) hQpos (by linarith)
    calc KcSPC.kap D * ‖KcSPC.Kf (J_AP D c x) β‖
        ≤ ((2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat) * ((X : ℝ) / (2 * (Q : ℝ))) :=
          mul_le_mul (hkapD.trans hDL') hKf_le (norm_nonneg _) (by positivity)
      _ ≤ ((2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat) * ((X : ℝ) / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat * (X : ℝ) / (Q : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ A_nat * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by
          rw [div_le_div_iff₀ hQpos (by positivity)]
          calc (2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat * (X : ℝ) * (Real.log (x : ℝ)) ^ (3 * A_nat + 14)
              = (2 : ℝ) ^ A_nat * (X : ℝ) * (Real.log (x : ℝ)) ^ Km := by rw [hKm_eq]; ring
            _ ≤ (2 : ℝ) ^ A_nat * (X : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_left hQ_ge_pow (by positivity)
  rw [expo_gAP_split D c x X (by omega) hc1 le_rfl β]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (2 * (2 : ℝ) ^ A_nat) * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) +
          (2 : ℝ) ^ A_nat * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := add_le_add hprime_bd hmodel_bd
    _ = (3 * (2 : ℝ) ^ A_nat) * (X : ℝ) / (Real.log (x : ℝ)) ^ (3 * A_nat + 14) := by ring

/-! ### Part 6a: Character sum & discrete Abel summation -/

/-- Character sum over admissible `r < q` for `c + r * D` coprime to `q`. -/
noncomputable def charSumAP (D c q a : ℕ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
    KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ))

/-- Major-arc main-term coefficient for `gAP D c x` at fraction `a / q`. -/
noncomputable def mcoefAP (D c q a : ℕ) : ℂ :=
  if q = 1 ∨ ¬ Nat.Coprime q D then 0
  else ((KcSPC.kap D : ℂ) / (Nat.totient q : ℂ)) * charSumAP D c q a

lemma charSumAP_eq_zero_of_not_coprime (D c q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hnc : ¬ Nat.Coprime q D) : charSumAP D c q a = 0 := by
  set g := Nat.gcd q D
  have hg_ne1 : g ≠ 1 := fun h => hnc h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D (by omega)
  set p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_left q D)
  have hpD : p ∣ D := hpg.trans (Nat.gcd_dvd_right q D)
  set s := q / p
  have hsq : s * p = q := Nat.div_mul_cancel hpq
  have hq_dvd_sD : q ∣ s * D := by
    rcases hpD with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, ← mul_assoc, hsq]
  have hshift : KcSPC.eF ((a : ℝ) / (p : ℝ)) * charSumAP D c q a = charSumAP D c q a := by
    unfold charSumAP
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => (r + s) % q) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hmod_eq : (c + ((r + s) % q) * D) % q = (c + r * D) % q := by
        have h2 : (c + (r + s) * D) % q = (c + r * D) % q := by
          rw [add_mul, ← add_assoc]
          rcases hq_dvd_sD with ⟨m, hm⟩
          rw [hm, Nat.add_mul_mod_self_left]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, h2]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_eq, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hr.2.gcd_eq_one
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have h1 : (r1 + s) % q = (r2 + s) % q := heq
      have : NeZero q := ⟨by omega⟩
      have hz : ((r1 + s : ℕ) : ZMod q) = ((r2 + s : ℕ) : ZMod q) := by
        rw [← ZMod.natCast_mod (r1 + s) q, ← ZMod.natCast_mod (r2 + s) q, h1]
      push_cast at hz
      have hz' : (r1 : ZMod q) = (r2 : ZMod q) := add_right_cancel hz
      have hv := congrArg ZMod.val hz'
      rwa [ZMod.val_natCast_of_lt hr1.1, ZMod.val_natCast_of_lt hr2.1] at hv
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      set r0 := (r + (q - s % q)) % q
      have hr0_lt : r0 < q := Nat.mod_lt _ (by omega)
      have hr0_add : (r0 + s) % q = r := by
        have hmod : (r0 + s) % q = (r + (q - s % q) + s) % q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
        have hsm : s % q < q := Nat.mod_lt s (by omega)
        have hdm : q * (s / q) + s % q = s := Nat.div_add_mod s q
        have hsum : r + (q - s % q) + s = r + q * (s / q + 1) := by rw [mul_add, mul_one]; omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.1]
      refine ⟨r0, ?_, hr0_add⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hr0_lt, ?_⟩
      have hmod_eq : (c + r0 * D) % q = (c + r * D) % q := by
        have h1 : (c + ((r0 + s) % q) * D) % q = (c + r0 * D) % q := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, add_mul, ← add_assoc]
          rcases hq_dvd_sD with ⟨m, hm⟩
          rw [hm, Nat.add_mul_mod_self_left]
        rw [hr0_add] at h1
        exact h1.symm
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_eq, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hr.2.gcd_eq_one
    · intro r _
      rw [← KcSPC.major_eF_add]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hdiv_add : q * ((r + s) / q) + (r + s) % q = r + s := Nat.div_add_mod (r + s) q
      have hsqR : (s : ℝ) * (p : ℝ) = (q : ℝ) := by exact_mod_cast hsq
      have hdmR : (q : ℝ) * ((r + s) / q : ℕ) + ((r + s) % q : ℕ) = (r : ℝ) + (s : ℝ) := by
        exact_mod_cast hdiv_add
      have hdiff : (a : ℝ) / (p : ℝ) + ((r * a : ℕ) : ℝ) / (q : ℝ) =
          ((((r + s) % q * a : ℕ) : ℝ) / (q : ℝ)) + ((((r + s) / q * a : ℕ) : ℤ) : ℝ) := by
        simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        field_simp [hqR, hpR]
        linear_combination -(a : ℝ) * hsqR - (a : ℝ) * (p : ℝ) * hdmR
      rw [hdiff, KcSPC.major_eF_add_int]
  have hne1 : KcSPC.eF ((a : ℝ) / (p : ℝ)) ≠ 1 := by
    intro h1
    unfold KcSPC.eF at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hre : 2 * Real.pi * ((a : ℝ) / (p : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have hmul : (((2 * Real.pi * ((a : ℝ) / (p : ℝ)) : ℝ) : ℂ)) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        simpa [mul_assoc, mul_comm, mul_left_comm] using hm
      exact Complex.ofReal_injective hmul
    have hap : (a : ℝ) / (p : ℝ) = (m : ℝ) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have ha_eq : (a : ℝ) = (p : ℝ) * (m : ℝ) := (div_eq_iff hpR).mp hap |>.trans (mul_comm _ _)
    have hm_nn : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) := by rw [← hap]; positivity
      exact_mod_cast this
    have ha_nat : a = p * m.toNat := by
      have h1 : (a : ℤ) = (p : ℤ) * m := by exact_mod_cast ha_eq
      have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
      have h3 : (a : ℤ) = ((p * m.toNat : ℕ) : ℤ) := by push_cast; rw [h2]; exact h1
      exact Int.ofNat.inj h3
    have hpa : p ∣ a := ⟨m.toNat, ha_nat⟩
    have hpgcd : p ∣ Nat.gcd a q := Nat.dvd_gcd hpa hpq
    rw [ha.gcd_eq_one] at hpgcd
    exact absurd (Nat.le_of_dvd one_pos hpgcd) (not_le.mpr hp.one_lt)
  have hsub : (KcSPC.eF ((a : ℝ) / (p : ℝ)) - 1) * charSumAP D c q a = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

lemma norm_charSumAP_of_coprime (D c q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hcop : Nat.Coprime q D) :
    ‖charSumAP D c q a‖ = if Squarefree q then 1 else 0 := by
  have hqpos : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have : NeZero q := ⟨hqpos.ne'⟩
  let uD : (ZMod q)ˣ := ZMod.unitOfCoprime D hcop.symm
  let dInv : ℕ := (uD⁻¹ : (ZMod q)ˣ).val.val
  have hdInv_cop : Nat.Coprime dInv q := by
    rw [← ZMod.isUnit_iff_coprime]
    have h1 : (dInv : ZMod q) = (uD⁻¹ : (ZMod q)ˣ).val := ZMod.natCast_zmod_val _
    rw [h1]; exact Units.isUnit _
  have hdInv_mul : (D : ZMod q) * (dInv : ZMod q) = 1 := by
    have h1 : (dInv : ZMod q) = (uD⁻¹ : (ZMod q)ˣ).val := ZMod.natCast_zmod_val _
    have h2 : (D : ZMod q) = (uD : ZMod q) := rfl
    rw [h1, h2]; exact Units.mul_inv uD
  have hbij : charSumAP D c q a =
      KcSPC.eF (-(((c * dInv * a : ℕ) : ℝ) / (q : ℝ))) *
        ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
          abelE ((u : ℝ) * ((dInv * a : ℕ) : ℝ) / (q : ℝ)) := by
    unfold charSumAP
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => (c + r * D) % q) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hqpos, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
      exact hr.2.symm.gcd_eq_one
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have hz : ((c + r1 * D : ℕ) : ZMod q) = ((c + r2 * D : ℕ) : ZMod q) := by
        rw [← ZMod.natCast_mod (c + r1 * D) q, ← ZMod.natCast_mod (c + r2 * D) q, heq]
      push_cast at hz
      have hz1 : (r1 : ZMod q) * (D : ZMod q) = (r2 : ZMod q) * (D : ZMod q) := add_left_cancel hz
      have hz2 := congrArg (fun x => x * (dInv : ZMod q)) hz1
      simp only [mul_assoc, hdInv_mul, mul_one] at hz2
      have hv := congrArg ZMod.val hz2
      rwa [ZMod.val_natCast_of_lt hr1.1, ZMod.val_natCast_of_lt hr2.1] at hv
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      let rZ : ZMod q := ((u : ZMod q) - (c : ZMod q)) * (dInv : ZMod q)
      refine ⟨rZ.val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨rZ.val_lt, ?_⟩
        rw [← ZMod.isUnit_iff_coprime]
        have hcalc : ((c + rZ.val * D : ℕ) : ZMod q) = (u : ZMod q) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp [rZ]
          rw [mul_assoc, mul_comm (dInv : ZMod q) (D : ZMod q), hdInv_mul, mul_one, add_sub_cancel]
        rw [hcalc]
        exact (ZMod.isUnit_iff_coprime u q).mpr hu.2
      · have hcalc : ((c + rZ.val * D : ℕ) : ZMod q) = (u : ZMod q) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp [rZ]
          rw [mul_assoc, mul_comm (dInv : ZMod q) (D : ZMod q), hdInv_mul, mul_one, add_sub_cancel]
        have hv := congrArg ZMod.val hcalc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hu.1] at hv
    · intro r _
      have heq_e : abelE ((((c + r * D) % q : ℕ) : ℝ) * ((dInv * a : ℕ) : ℝ) / (q : ℝ)) =
          KcSPC.eF ((((c + r * D) % q : ℕ) : ℝ) * ((dInv * a : ℕ) : ℝ) / (q : ℝ)) := rfl
      rw [heq_e, ← KcSPC.major_eF_add]
      let diffZ : ℤ := ((((c + r * D) % q) * (dInv * a) : ℕ) : ℤ) - ((c * dInv * a : ℕ) : ℤ) -
          ((r * a : ℕ) : ℤ)
      have hz : (diffZ : ZMod q) = 0 := by
        dsimp only [diffZ]
        push_cast
        linear_combination (r : ZMod q) * (a : ZMod q) * hdInv_mul
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ q).mp hz
      have hreal : -(((c * dInv * a : ℕ) : ℝ) / (q : ℝ)) +
            (((c + r * D) % q : ℕ) : ℝ) * ((dInv * a : ℕ) : ℝ) / (q : ℝ) =
          (((r * a : ℕ) : ℝ) / (q : ℝ)) + (k : ℝ) := by
        have hkR : (((c + r * D) % q : ℕ) : ℝ) * ((dInv * a : ℕ) : ℝ) - ((c * dInv * a : ℕ) : ℝ) -
            ((r * a : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) := by
          have hk' : (diffZ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
          dsimp only [diffZ] at hk'
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at hk' ⊢
          linarith
        field_simp [hqR]
        linarith
      rw [hreal, KcSPC.major_eF_add_int]
  rw [hbij, class_split_aux_ramanujan q (dInv * a) hq (hdInv_cop.mul_left ha),
    norm_mul, KcSPC.major_eF_norm, one_mul, Complex.norm_intCast]
  by_cases hsq : Squarefree q
  · rw [if_pos hsq]
    have h1 : |(ArithmeticFunction.moebius q : ℤ)| = 1 :=
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
    rw [← Int.cast_abs, h1]; norm_num
  · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

lemma norm_mcoefAP (D c q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ‖mcoefAP D c q a‖ =
      if q = 1 ∨ ¬ Nat.Coprime q D ∨ ¬ Squarefree q then 0
      else KcSPC.kap D / (Nat.totient q : ℝ) := by
  unfold mcoefAP
  by_cases h1 : q = 1 ∨ ¬ Nat.Coprime q D
  · rw [if_pos h1, if_pos (by tauto), norm_zero]
  · rw [if_neg h1]
    have hcop : Nat.Coprime q D := by tauto
    have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkap0,
      Complex.norm_natCast, norm_charSumAP_of_coprime D c q a hq ha hcop]
    by_cases hsq : Squarefree q
    · rw [if_pos hsq, if_neg (by tauto), mul_one]
    · rw [if_neg hsq, if_pos (by tauto), mul_zero]

/-- Discrete Abel summation on a single AP class. -/
lemma abel_ap_class (J : ℕ) (f : ℕ → ℝ) (μ γ E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ m : ℕ, m < J → |(∑ j ∈ Finset.range (m + 1), f j) - μ * ((m + 1 : ℕ) : ℝ)| ≤ E) :
    ‖(∑ j ∈ Finset.range J, (f j : ℂ) * KcSPC.eF ((j : ℝ) * γ)) -
        (μ : ℂ) * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ≤
      E * (1 + 2 * Real.pi * (J : ℝ) * |γ|) := by
  rw [← sum_range_eF_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ j ∈ Finset.range J,
      (f j : ℂ) * KcSPC.eF ((j : ℝ) * γ) - (μ : ℂ) * KcSPC.eF ((j : ℝ) * γ) =
      (((f j - μ : ℝ) : ℂ)) * KcSPC.eF ((j : ℝ) * γ) := by
    intro j _; push_cast; ring
  rw [Finset.sum_congr rfl hrew]
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · simp [hE]
  let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (f j - μ)
  have hS0 : S 0 = 0 := by simp [S]
  have hS_bd : ∀ m ≤ J, |S m| ≤ E := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa [hS0] using hE
    · have hm1 : m - 1 < J := by omega
      have h1 := hbound (m - 1) hm1
      have hmeq : m - 1 + 1 = m := by omega
      rw [hmeq] at h1
      have hSeq : S m = (∑ j ∈ Finset.range m, f j) - μ * (m : ℝ) := by
        dsimp [S]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rwa [hSeq]
  have hparts : ∑ j ∈ Finset.range J, (((f j - μ : ℝ) : ℂ)) * KcSPC.eF ((j : ℝ) * γ) =
      (S J : ℂ) * KcSPC.eF (((J - 1 : ℕ) : ℝ) * γ) +
        ∑ j ∈ Finset.range (J - 1), (S (j + 1) : ℂ) *
          (KcSPC.eF ((j : ℝ) * γ) - KcSPC.eF (((j + 1 : ℕ) : ℝ) * γ)) := by
    have hJeq : J = (J - 1) + 1 := by omega
    have hind : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (((f j - μ : ℝ) : ℂ)) * KcSPC.eF ((j : ℝ) * γ) =
          (S (n + 1) : ℂ) * KcSPC.eF ((n : ℝ) * γ) +
            ∑ j ∈ Finset.range n, (S (j + 1) : ℂ) *
              (KcSPC.eF ((j : ℝ) * γ) - KcSPC.eF (((j + 1 : ℕ) : ℝ) * γ)) := by
      intro n
      induction n with
      | zero => simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hstep : S (k + 1 + 1) = S (k + 1) + (f (k + 1) - μ) := by
          dsimp [S]; rw [Finset.sum_range_succ]
        rw [hstep]; push_cast; ring
    conv_lhs => rw [hJeq]
    rw [hind (J - 1), ← hJeq]
  rw [hparts]
  refine (norm_add_le _ _).trans ?_
  have hT1 : ‖(S J : ℂ) * KcSPC.eF (((J - 1 : ℕ) : ℝ) * γ)‖ ≤ E := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, KcSPC.major_eF_norm, mul_one]
    exact hS_bd J le_rfl
  have hT2 : ‖∑ j ∈ Finset.range (J - 1), (S (j + 1) : ℂ) *
      (KcSPC.eF ((j : ℝ) * γ) - KcSPC.eF (((j + 1 : ℕ) : ℝ) * γ))‖ ≤
      E * (2 * Real.pi * (J : ℝ) * |γ|) := by
    calc _ ≤ ∑ j ∈ Finset.range (J - 1),
            ‖(S (j + 1) : ℂ) * (KcSPC.eF ((j : ℝ) * γ) - KcSPC.eF (((j + 1 : ℕ) : ℝ) * γ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (J - 1), (E * (2 * Real.pi * |γ|)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < J - 1 := Finset.mem_range.mp hj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hS_bd (j + 1) (by omega)
          have h2 : ‖KcSPC.eF ((j : ℝ) * γ) - KcSPC.eF (((j + 1 : ℕ) : ℝ) * γ)‖ ≤ 2 * Real.pi * |γ| := by
            refine (KcSPC.major_eF_sub_le _ _).trans_eq ?_
            push_cast
            rw [show (j : ℝ) * γ - ((j : ℝ) + 1) * γ = -γ by ring, abs_neg]
          exact mul_le_mul h1 h2 (norm_nonneg _) hE
      _ = ((J - 1 : ℕ) : ℝ) * (E * (2 * Real.pi * |γ|)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (E * (2 * Real.pi * |γ|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le J 1
      _ = E * (2 * Real.pi * (J : ℝ) * |γ|) := by ring
  linarith

end KcProgComp
