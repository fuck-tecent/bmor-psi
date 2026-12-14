import Mathlib
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.FourierDigits
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.CosetL2
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.CarryAndWeyl

open scoped BigOperators
open Finset

namespace MauduitRivat2009

noncomputable section

lemma linearize_shift_sum {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (μ M r : ℕ) :
    ‖∑ n ∈ range (M * q ^ μ),
        fTrunc q α (2 * μ) ((n + r) ^ 2) * star (fTrunc q α (2 * μ) (n ^ 2))‖ ≤
      ∑ h ∈ range (q ^ μ), ∑ k ∈ range (q ^ μ),
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ∑ n₀ ∈ range (q ^ μ),
            ‖∑ m ∈ range M,
              eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (m : ℝ) / ((q ^ μ : ℕ) : ℝ))‖ := by
  set Q := q ^ μ
  have hQpos : 0 < Q := pow_pos (by omega) μ
  have hQ2 : q ^ (2 * μ) = Q * Q := by rw [two_mul, pow_add]
  have hsplit_n :
      ∑ n ∈ range (M * Q), fTrunc q α (2 * μ) ((n + r) ^ 2) * star (fTrunc q α (2 * μ) (n ^ 2)) =
      ∑ n₀ ∈ range Q, ∑ m ∈ range M,
        fTrunc q α (2 * μ) ((m * Q + n₀ + r) ^ 2) * star (fTrunc q α (2 * μ) ((m * Q + n₀) ^ 2)) := by
    rw [sum_range_mul M Q, Finset.sum_comm]
  rw [hsplit_n]
  have htri :
      ‖∑ n₀ ∈ range Q, ∑ m ∈ range M,
          fTrunc q α (2 * μ) ((m * Q + n₀ + r) ^ 2) * star (fTrunc q α (2 * μ) ((m * Q + n₀) ^ 2))‖ ≤
      ∑ n₀ ∈ range Q,
        ‖∑ m ∈ range M,
          fTrunc q α (2 * μ) ((m * Q + n₀ + r) ^ 2) * star (fTrunc q α (2 * μ) ((m * Q + n₀) ^ 2))‖ :=
    norm_sum_le _ _
  have hinner_bound : ∀ n₀ ∈ range Q,
      ‖∑ m ∈ range M,
          fTrunc q α (2 * μ) ((m * Q + n₀ + r) ^ 2) * star (fTrunc q α (2 * μ) ((m * Q + n₀) ^ 2))‖ ≤
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ‖∑ m ∈ range M,
            eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (m : ℝ) / (Q : ℝ))‖ := by
    intro n₀ _
    set a₀ := n₀ ^ 2 / Q
    set b₀ := n₀ ^ 2 % Q
    set a₁ := (n₀ + r) ^ 2 / Q
    set b₁ := (n₀ + r) ^ 2 % Q
    have hb₀_lt : b₀ < Q := Nat.mod_lt _ hQpos
    have hb₁_lt : b₁ < Q := Nat.mod_lt _ hQpos
    have hf_sq : ∀ x m : ℕ,
        fTrunc q α (2 * μ) ((m * Q + x) ^ 2) =
          fTrunc q α μ (x ^ 2 / Q + 2 * x * m) * fDigit q α (x ^ 2 % Q) := by
      intro x m
      have hexp : (m * Q + x) ^ 2 = ((x ^ 2 / Q + 2 * x * m) * Q + x ^ 2 % Q) + m ^ 2 * q ^ (2 * μ) := by
        have hdm := Nat.div_add_mod (x ^ 2) Q
        rw [hQ2]
        nlinarith
      rw [hexp, fTrunc_periodic, fTrunc_eq_mul_split hq α μ _ _ (Nat.mod_lt _ hQpos)]
    have hpull :
        ∑ m ∈ range M,
          fTrunc q α (2 * μ) ((m * Q + n₀ + r) ^ 2) * star (fTrunc q α (2 * μ) ((m * Q + n₀) ^ 2)) =
        (fDigit q α b₁ * star (fDigit q α b₀)) *
          ∑ m ∈ range M,
            fTrunc q α μ (a₁ + 2 * (n₀ + r) * m) * star (fTrunc q α μ (a₀ + 2 * n₀ * m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have heq1 : m * Q + n₀ + r = m * Q + (n₀ + r) := by omega
      rw [heq1, hf_sq (n₀ + r) m, hf_sq n₀ m, star_mul']
      ring
    rw [hpull, norm_mul, norm_mul, norm_star, norm_fDigit, norm_fDigit, mul_one, one_mul]
    have hexpand :
        ∑ m ∈ range M,
          fTrunc q α μ (a₁ + 2 * (n₀ + r) * m) * star (fTrunc q α μ (a₀ + 2 * n₀ * m)) =
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          (fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ)) *
            eAdd (((h : ℝ) * (a₁ : ℝ) - (k : ℝ) * (a₀ : ℝ)) / (Q : ℝ))) *
          ∑ m ∈ range M,
            eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (m : ℝ) / (Q : ℝ)) := by
      have hterm : ∀ m ∈ range M,
          fTrunc q α μ (a₁ + 2 * (n₀ + r) * m) * star (fTrunc q α μ (a₀ + 2 * n₀ * m)) =
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            (fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ)) *
              eAdd (((h : ℝ) * (a₁ : ℝ) - (k : ℝ) * (a₀ : ℝ)) / (Q : ℝ))) *
            eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (m : ℝ) / (Q : ℝ)) := by
        intro m _
        rw [fTrunc_eq_sum_fHat hq α μ (a₁ + 2 * (n₀ + r) * m),
          fTrunc_eq_sum_fHat hq α μ (a₀ + 2 * n₀ * m), star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul', star_eAdd]
        have hQR : ((q : ℝ) ^ μ) = (Q : ℝ) := (Nat.cast_pow q μ).symm
        simp only [hQR]
        have hreord :
            fHat q α μ (h : ℤ) * eAdd ((h : ℝ) * ((a₁ + 2 * (n₀ + r) * m : ℕ) : ℝ) / (Q : ℝ)) *
              (star (fHat q α μ (k : ℤ)) * eAdd (-((k : ℝ) * ((a₀ + 2 * n₀ * m : ℕ) : ℝ) / (Q : ℝ)))) =
            (fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ))) *
              (eAdd ((h : ℝ) * ((a₁ + 2 * (n₀ + r) * m : ℕ) : ℝ) / (Q : ℝ)) *
                eAdd (-((k : ℝ) * ((a₀ + 2 * n₀ * m : ℕ) : ℝ) / (Q : ℝ)))) := by ring
        rw [hreord, ← eAdd_add,
          mul_assoc (fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ))), ← eAdd_add]
        refine congrArg (fun z : ℂ => (fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ))) * z) ?_
        refine congrArg eAdd ?_
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_mul,
          Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
        norm_num
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    calc ‖∑ h ∈ range Q, ∑ k ∈ range Q, _‖
        ≤ ∑ h ∈ range Q, ‖∑ k ∈ range Q, _‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖(fHat q α μ (h : ℤ) * star (fHat q α μ (k : ℤ)) *
              eAdd (((h : ℝ) * (a₁ : ℝ) - (k : ℝ) * (a₀ : ℝ)) / (Q : ℝ))) *
              ∑ m ∈ range M,
                eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                  (m : ℝ) / (Q : ℝ))‖ :=
          Finset.sum_le_sum fun h _ => norm_sum_le _ _
      _ = ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
              ‖∑ m ∈ range M,
                eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                  (m : ℝ) / (Q : ℝ))‖ := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_star, norm_eAdd, mul_one]
  calc ‖∑ n₀ ∈ range Q, ∑ m ∈ range M, _‖
      ≤ ∑ n₀ ∈ range Q, ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
            ‖∑ m ∈ range M,
              eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (m : ℝ) / (Q : ℝ))‖ :=
        le_trans htri (Finset.sum_le_sum hinner_bound)
    _ = ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
            ∑ n₀ ∈ range Q,
              ‖∑ m ∈ range M,
                eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                  (m : ℝ) / (Q : ℝ))‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

def distMod (d : ℕ) (a : ℤ) : ℕ :=
  min (a % (d : ℤ)).toNat (d - (a % (d : ℤ)).toNat)

lemma distMod_le_half {d : ℕ} (hd : 0 < d) (a : ℤ) : 2 * distMod d a ≤ d := by
  unfold distMod
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hlt : (a % (d : ℤ)).toNat < d := by
    have h1 := Int.emod_lt_of_pos a hdZ
    have h0 := Int.emod_nonneg a (ne_of_gt hdZ)
    omega
  omega

lemma distMod_le_iff_exists_dvd {d S : ℕ} (hd : 0 < d) (a : ℤ)
    (h : distMod d a ≤ S) :
    ∃ s ∈ Finset.Icc (-(S : ℤ)) (S : ℤ), (d : ℤ) ∣ (a - s) := by
  unfold distMod at h
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  set c : ℕ := (a % (d : ℤ)).toNat
  have hcZ : (c : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hdZ))
  have hclt : c < d := by
    have h1 := Int.emod_lt_of_pos a hdZ
    omega
  have hdvd_c : (d : ℤ) ∣ (a - (c : ℤ)) := by
    rw [hcZ]
    refine ⟨a / (d : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod a (d : ℤ)
    linarith
  rcases le_or_gt c (d - c) with hle | hgt
  · have hcS : c ≤ S := by rwa [min_eq_left hle] at h
    refine ⟨(c : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd_c⟩
  · have hdcS : d - c ≤ S := by rwa [min_eq_right (le_of_lt hgt)] at h
    refine ⟨(c : ℤ) - (d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases hdvd_c with ⟨k, hk⟩
    exact ⟨k + 1, by linarith⟩

def mainCosetTerm (Q M d : ℕ) (b : ℤ) : ℝ :=
  if distMod d b = 0 then (M : ℝ)
  else min (M : ℝ) ((Q : ℝ) / (2 * (distMod d b : ℝ)))

lemma mainCosetTerm_nonneg (Q M d : ℕ) (b : ℤ) : 0 ≤ mainCosetTerm Q M d b := by
  unfold mainCosetTerm
  split_ifs <;> positivity

lemma mainCosetTerm_le_M (Q M d : ℕ) (b : ℤ) : mainCosetTerm Q M d b ≤ (M : ℝ) := by
  unfold mainCosetTerm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma linear_coset_reindex {Q M d B c : ℕ} (hQpos : 0 < Q) (hBpos : 0 < B)
    (hQ_eq : Q = d * B) {a a' b : ℤ} (ha_eq : a = (d : ℤ) * a')
    (hb_split : b = (d : ℤ) * (b / (d : ℤ)) + (c : ℤ)) (hcop : Int.gcd a' B = 1) :
    ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
    ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ := by
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hBZ : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hBpos
  let phi : ℕ → ℕ := fun r₀ => ((a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ)).toNat
  have hbez : a' * Int.gcdA a' B + (B : ℤ) * Int.gcdB a' B = 1 := by
    have h := Int.gcd_eq_gcd_ab a' B
    rw [hcop, Nat.cast_one] at h
    linarith
  refine Finset.sum_bij (fun r₀ _ => phi r₀) ?_ ?_ ?_ ?_
  · intro r₀ _
    have h1 := Int.emod_lt_of_pos (a' * (r₀ : ℤ) + b / (d : ℤ)) hBZ
    have h0 := Int.emod_nonneg (a' * (r₀ : ℤ) + b / (d : ℤ)) (ne_of_gt hBZ)
    have hphiZ : (phi r₀ : ℤ) = (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) := Int.toNat_of_nonneg h0
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    have hr1lt : (r₁ : ℤ) < (B : ℤ) := by exact_mod_cast (Finset.mem_range.mp hr₁)
    have hr2lt : (r₂ : ℤ) < (B : ℤ) := by exact_mod_cast (Finset.mem_range.mp hr₂)
    have hphi1 : (phi r₁ : ℤ) = (a' * (r₁ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hphi2 : (phi r₂ : ℤ) = (a' * (r₂ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hmodZ : (a' * (r₁ : ℤ) + b / (d : ℤ)) % (B : ℤ) = (a' * (r₂ : ℤ) + b / (d : ℤ)) % (B : ℤ) := by
      rw [← hphi1, ← hphi2, heq]
    have hdvd1 : (B : ℤ) ∣ a' * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub : (B : ℤ) ∣ ((a' * (r₁ : ℤ) + b / (d : ℤ)) - (a' * (r₂ : ℤ) + b / (d : ℤ))) :=
        Int.modEq_iff_dvd.mp hmodZ.symm
      simpa [show (a' * (r₁ : ℤ) + b / (d : ℤ)) - (a' * (r₂ : ℤ) + b / (d : ℤ)) =
        a' * ((r₁ : ℤ) - (r₂ : ℤ)) by ring] using hsub
    have hcopZ : IsCoprime (B : ℤ) a' := ⟨Int.gcdB a' B, Int.gcdA a' B, by linarith⟩
    have hdvd2 : (B : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd1
    rcases hdvd2 with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · intro j hj
    have hjlt : j < B := Finset.mem_range.mp hj
    set r₀ : ℕ := ((Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) % (B : ℤ)).toNat
    have hr0Z : (r₀ : ℤ) = (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hr0_lt : r₀ < B := by
      have h1 := Int.emod_lt_of_pos (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) hBZ
      omega
    refine ⟨r₀, Finset.mem_range.mpr hr0_lt, ?_⟩
    have hdvd : (B : ℤ) ∣ ((a' * (r₀ : ℤ) + b / (d : ℤ)) - (j : ℤ)) := by
      have hm1 : (r₀ : ℤ) ≡ Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ)) [ZMOD (B : ℤ)] := by
        rw [hr0Z]; exact Int.mod_modEq _ _
      have hm2 := (hm1.mul_left a').add_right (b / (d : ℤ))
      have hm3 : a' * (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) + b / (d : ℤ) ≡ (j : ℤ) [ZMOD (B : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Int.gcdB a' B * ((j : ℤ) - b / (d : ℤ)), ?_⟩
        have h1 : 1 - a' * Int.gcdA a' B = (B : ℤ) * Int.gcdB a' B := by linarith
        calc (j : ℤ) - (a' * (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) + b / (d : ℤ))
            = (1 - a' * Int.gcdA a' B) * ((j : ℤ) - b / (d : ℤ)) := by ring
          _ = ((B : ℤ) * Int.gcdB a' B) * ((j : ℤ) - b / (d : ℤ)) := by rw [h1]
          _ = (B : ℤ) * (Int.gcdB a' B * ((j : ℤ) - b / (d : ℤ))) := by ring
      exact (Int.modEq_iff_dvd.mp (hm2.trans hm3).symm)
    have hmod : (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) = (j : ℤ) % (B : ℤ) :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    have hjmod : (j : ℤ) % (B : ℤ) = (j : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [phi, hmod, hjmod, Int.toNat_natCast]
  · intro r₀ _
    refine congrArg norm ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    have hphiZ : (phi r₀ : ℤ) = (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    set qk : ℤ := (a' * (r₀ : ℤ) + b / (d : ℤ)) / (B : ℤ)
    have hdiv : a' * (r₀ : ℤ) + b / (d : ℤ) = (B : ℤ) * qk + (phi r₀ : ℤ) := by
      rw [hphiZ]; exact (Int.mul_ediv_add_emod _ _).symm
    have harg : (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)) =
        ((((c + d * phi r₀ : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ)) + ((qk * (m : ℤ) : ℤ) : ℝ) := by
      have hab : a * (r₀ : ℤ) + b = (Q : ℤ) * qk + ((c + d * phi r₀ : ℕ) : ℤ) := by
        rw [ha_eq, hb_split, hQ_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        nlinarith
      rw [hab, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
      field_simp [hQne]
      ring
    rw [harg, eAdd_add_int]

lemma linear_coset_sum_bound {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (a b : ℤ) :
    let d := Int.gcd a Q
    ∑ n₀ ∈ range Q, ‖∑ m ∈ range M, eAdd (((a * (n₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ ≤
      (d : ℝ) * mainCosetTerm Q M d b + (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by
  intro d
  have hQpos : 0 < Q := by omega
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hd_dvd_Q : d ∣ Q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a Q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_Q hQpos
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a Q
  set B := Q / d
  have hQ_eq : Q = d * B := (Nat.mul_div_cancel' hd_dvd_Q).symm
  have hBpos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hQ_eq; omega)
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
  set a' : ℤ := a / (d : ℤ)
  have ha_eq : a = (d : ℤ) * a' := (Int.mul_ediv_cancel' hd_dvd_a).symm
  have hcop : Int.gcd a' B = 1 := by
    have h1 : Int.gcd ((d : ℤ) * a') ((d * B : ℕ) : ℤ) = d * Int.gcd a' B := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [← ha_eq, ← hQ_eq] at h1
    change d = d * Int.gcd a' B at h1
    nlinarith
  -- Step 1: Collapse period of length B, getting d * ∑ r₀ ∈ range B, ...
  have hcollapse :
      ∑ n₀ ∈ range Q, ‖∑ m ∈ range M, eAdd (((a * (n₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
      (d : ℝ) * ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ := by
    rw [hQ_eq, sum_range_mul d B]
    have hper : ∀ q₀ ∈ range d, ∀ r₀ ∈ range B,
        ‖∑ m ∈ range M, eAdd (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ =
        ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ := by
      intro q₀ _ r₀ _
      refine congrArg norm ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ)) =
          (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ)) + ((a' * (q₀ : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
        rw [ha_eq]
        have hdRne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        push_cast
        field_simp [hdRne, hBne]
        ring
      rw [harg, eAdd_add_int]
    have hsum_q0 : ∀ q₀ ∈ range d,
        ∑ r₀ ∈ range B,
          ‖∑ m ∈ range M, eAdd (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ =
        ∑ r₀ ∈ range B,
          ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ :=
      fun q₀ hq₀ => Finset.sum_congr rfl fun r₀ hr₀ => hper q₀ hq₀ r₀ hr₀
    rw [Finset.sum_congr rfl hsum_q0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hQ_eq]
  -- Step 2: Reindex r₀ ↦ j = ((a' * r₀ + b / d) % B).toNat (bijection on range B)
  set c : ℕ := (b % (d : ℤ)).toNat
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hcZ : (c : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b (ne_of_gt hdZ))
  have hclt : c < d := by have := Int.emod_lt_of_pos b hdZ; omega
  have hb_split : b = (d : ℤ) * (b / (d : ℤ)) + (c : ℤ) := by
    rw [hcZ]; exact (Int.mul_ediv_add_emod b (d : ℤ)).symm
  have hreindex :
      ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
      ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ :=
    linear_coset_reindex hQpos hBpos hQ_eq ha_eq hb_split hcop
  rw [hcollapse, hreindex]
  -- Step 3: Bound ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd (((c + d * j) / Q) * m)‖
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hlogB_le : Real.log (B : ℝ) ≤ Real.log (Q : ℝ) := by
    have hBQ : B ≤ Q := Nat.div_le_self Q d
    exact Real.log_le_log (by positivity) (by exact_mod_cast hBQ)
  -- Helper: bound for a single residue u ∈ [0, Q) using min(u, Q - u)
  have hres_bound : ∀ u : ℕ, u < Q → 0 < min u (Q - u) →
      ‖∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
        (Q : ℝ) / (2 * ((min u (Q - u) : ℕ) : ℝ)) := by
    intro u hu hmin_pos
    have hdist : ((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ) ≤ distInt ((u : ℝ) / (Q : ℝ)) := by
      unfold distInt
      set k := round ((u : ℝ) / (Q : ℝ))
      have huR : 0 ≤ (u : ℝ) / (Q : ℝ) := by positivity
      have hu1 : (u : ℝ) / (Q : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < Q)]; exact_mod_cast hu
      have hk01 : k = 0 ∨ k = 1 := by
        have h1 : |((u : ℝ) / (Q : ℝ)) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
        rw [abs_le] at h1
        have hge : (-1 : ℝ) < (k : ℝ) := by linarith
        have hle : (k : ℝ) < 2 := by linarith
        have hkge : (0 : ℤ) ≤ k := by
          have : (-1 : ℤ) < k := by exact_mod_cast hge
          omega
        have hkle : k ≤ 1 := by
          have : k < (2 : ℤ) := by exact_mod_cast hle
          omega
        omega
      rcases hk01 with hk0 | hk1
      · rw [hk0, Int.cast_zero, sub_zero, abs_of_nonneg huR]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (min_le_left u (Q - u))
      · rw [hk1, Int.cast_one, abs_of_neg (by linarith)]
        have heq : -((u : ℝ) / (Q : ℝ) - 1) = ((Q - u : ℕ) : ℝ) / (Q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hu)]; field_simp [hQne]; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (min_le_right u (Q - u))
    have hpos_dist : 0 < distInt ((u : ℝ) / (Q : ℝ)) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hmin_pos) (by positivity)) hdist
    have hcomm : ∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ)) =
        ∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ))) :=
      Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    rw [hcomm]
    calc ‖∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ)))‖
        ≤ 1 / (2 * distInt ((u : ℝ) / (Q : ℝ))) := norm_geom_eAdd_le_inv M _ hpos_dist
      _ ≤ 1 / (2 * (((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ))) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      _ = (Q : ℝ) / (2 * ((min u (Q - u) : ℕ) : ℝ)) := by
          have hmp : ((min u (Q - u) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmin_pos)
          field_simp [hQne, hmp]
  -- Case B = 1 vs B ≥ 2
  by_cases hB1 : B = 1
  · have hdQ : d = Q := by rw [hQ_eq, hB1, mul_one]
    rw [hB1, Finset.sum_range_one]
    simp only [mul_zero, add_zero]
    have hmain : ‖∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
      have hdm_eq : distMod d b = min c (Q - c) := by
        simp only [distMod, c, hdQ]
      unfold mainCosetTerm
      split_ifs with h0
      · have hcomm : ∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ)) =
            ∑ m ∈ range M, eAdd ((m : ℝ) * ((c : ℝ) / (Q : ℝ))) :=
          Finset.sum_congr rfl fun m _ => by rw [mul_comm]
        rw [hcomm]; exact norm_geom_eAdd_le M _
      · apply le_min
        · have hcomm : ∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ)) =
              ∑ m ∈ range M, eAdd ((m : ℝ) * ((c : ℝ) / (Q : ℝ))) :=
            Finset.sum_congr rfl fun m _ => by rw [mul_comm]
          rw [hcomm]; exact norm_geom_eAdd_le M _
        · rw [hdm_eq]
          have hpos : 0 < min c (Q - c) := Nat.pos_of_ne_zero (by rwa [← hdm_eq])
          exact hres_bound c (by omega) hpos
    have hnn : 0 ≤ (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by positivity
    linarith [mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg d)]
  · have hB2 : 2 ≤ B := by omega
    -- Bound j = 0 and j = B - 1 together by mainCosetTerm Q M d b + B
    have hj0_jlast :
        ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ +
        ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
          mainCosetTerm Q M d b + (B : ℝ) := by
      have h2d_le_Q : 2 * d ≤ Q := by rw [hQ_eq]; nlinarith
      have hc_lt_Q : c < Q := by omega
      have hlast_eq : c + d * (B - 1) = Q - (d - c) := by
        have h1 : d * (B - 1) + d = Q := by
          have hB1 : B = (B - 1) + 1 := by omega
          rw [hQ_eq]
          conv_rhs => rw [hB1]
          ring
        omega
      have hlast_lt_Q : c + d * (B - 1) < Q := by rw [hlast_eq]; omega
      have hmin_0 : min c (Q - c) = c := by
        apply min_eq_left; omega
      have hmin_last : min (c + d * (B - 1)) (Q - (c + d * (B - 1))) = d - c := by
        rw [hlast_eq]
        have hsub : Q - (Q - (d - c)) = d - c := by omega
        rw [hsub]
        apply min_eq_right; omega
      have hdm_def : distMod d b = min c (d - c) := rfl
      have hcomm0 : ∀ u : ℕ, ‖∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (M : ℝ) := by
        intro u
        have : ∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ)) =
            ∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ))) :=
          Finset.sum_congr rfl fun m _ => by rw [mul_comm]
        rw [this]; exact norm_geom_eAdd_le M _
      rcases le_or_gt c (d - c) with hle | hgt
      · -- j = 0 is the main term, j = B - 1 has d - c ≥ d / 2 so ≤ Q / (2*(d-c)) ≤ B
        have hdm_c : distMod d b = c := by rw [hdm_def, min_eq_left hle]
        have h1 : ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
          simp only [mul_zero, add_zero]
          unfold mainCosetTerm
          rw [hdm_c]
          split_ifs with hc0
          · exact hcomm0 c
          · apply le_min (hcomm0 c)
            have h := hres_bound c hc_lt_Q (by rw [hmin_0]; omega)
            rwa [hmin_0] at h
        have h2 : ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (B : ℝ) := by
          have hdc_pos : 0 < d - c := by omega
          have h := hres_bound (c + d * (B - 1)) hlast_lt_Q (by rw [hmin_last]; exact hdc_pos)
          rw [hmin_last] at h
          have h2dc : (d : ℝ) ≤ 2 * ((d - c : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * (d - c))
          have hQB : (Q : ℝ) / (2 * ((d - c : ℕ) : ℝ)) ≤ (B : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            nlinarith
          exact le_trans h hQB
        linarith
      · -- j = B - 1 is the main term, j = 0 has c > d - c so 2*c ≥ d, hence ≤ B
        have hdm_dc : distMod d b = d - c := by rw [hdm_def, min_eq_right (le_of_lt hgt)]
        have hdc_pos : 0 < d - c := by omega
        have h1 : ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (B : ℝ) := by
          simp only [mul_zero, add_zero]
          have hc_pos : 0 < c := by omega
          have h := hres_bound c hc_lt_Q (by rw [hmin_0]; exact hc_pos)
          rw [hmin_0] at h
          have h2c : (d : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * c)
          have hQB : (Q : ℝ) / (2 * (c : ℝ)) ≤ (B : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            nlinarith
          exact le_trans h hQB
        have h2 : ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
          unfold mainCosetTerm
          rw [hdm_dc, if_neg (Nat.ne_of_gt hdc_pos)]
          apply le_min (hcomm0 _)
          have h := hres_bound (c + d * (B - 1)) hlast_lt_Q (by rw [hmin_last]; exact hdc_pos)
          rwa [hmin_last] at h
        linarith
    -- Bound middle terms j ∈ Ico 1 (B - 1)
    have hmid :
        ∑ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
        (B : ℝ) * (1 + Real.log (B : ℝ)) := by
      have hterm : ∀ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
            ((B : ℝ) / 2) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ)) := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hu_lt : c + d * j < Q := by
          have hdj : d * (j + 1) ≤ d * B := Nat.mul_le_mul_left d (by omega)
          rw [hQ_eq]; nlinarith
        have hmin_ge : d * min j (B - 1 - j) ≤ min (c + d * j) (Q - (c + d * j)) := by
          have h1 : d * j ≤ c + d * j := by omega
          have h2 : d * (B - 1 - j) ≤ Q - (c + d * j) := by
            have hQ1 : d * (B - 1 - j) + d * (j + 1) = Q := by
              rw [hQ_eq, ← mul_add]; congr 1; omega
            have hdj1 : c + d * j ≤ d * (j + 1) := by nlinarith
            omega
          apply le_min
          · exact le_trans (Nat.mul_le_mul_left d (min_le_left _ _)) h1
          · exact le_trans (Nat.mul_le_mul_left d (min_le_right _ _)) h2
        have hmin_pos : 0 < min (c + d * j) (Q - (c + d * j)) := by
          have : 0 < d * min j (B - 1 - j) := Nat.mul_pos hd_pos (by omega)
          omega
        have hrb := hres_bound (c + d * j) hu_lt hmin_pos
        have hle_min : (Q : ℝ) / (2 * ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ)) ≤
            ((B : ℝ) / 2) * ((1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ)) := by
          have hm1_pos : (0 : ℝ) < (d * min j (B - 1 - j) : ℕ) := by
            have : 0 < d * min j (B - 1 - j) := Nat.mul_pos hd_pos (by omega)
            exact_mod_cast this
          have hstep : (Q : ℝ) / (2 * ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ)) ≤
              (Q : ℝ) / (2 * ((d * min j (B - 1 - j) : ℕ) : ℝ)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have : ((d * min j (B - 1 - j) : ℕ) : ℝ) ≤ ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ) := by
              exact_mod_cast hmin_ge
            linarith
          have heq : (Q : ℝ) / (2 * ((d * min j (B - 1 - j) : ℕ) : ℝ)) =
              ((B : ℝ) / 2) * ((1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ)) := by
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            have hdRne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
            have hmnne : ((min j (B - 1 - j) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hQR, Nat.cast_mul]
            field_simp [hdRne, hmnne]
          rwa [heq] at hstep
        have hinv_le : (1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ) ≤
            (1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) := by
          rcases le_or_gt j (B - 1 - j) with hle' | hgt'
          · rw [min_eq_left hle']
            have : (0 : ℝ) ≤ 1 / ((B - 1 - j : ℕ) : ℝ) := by positivity
            linarith
          · rw [min_eq_right (le_of_lt hgt')]
            have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
            linarith
        exact le_trans hrb (le_trans hle_min (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
      have hs1 : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (B : ℝ) := by
        have hsub : Finset.Ico 1 (B - 1) ⊆ Finset.Icc 1 B := by
          intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (sum_inv_le_one_add_log B hBpos)
      have hs2 : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) ≤ 1 + Real.log (B : ℝ) := by
        have hbij : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) =
            ∑ l ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (l : ℝ) := by
          refine Finset.sum_bij (fun j _ => B - 1 - j) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro x hx y hy hxy; simp only [Finset.mem_Ico] at hx hy; omega
          · intro l hl; simp only [Finset.mem_Ico] at hl
            exact ⟨B - 1 - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hbij]; exact hs1
      calc ∑ j ∈ Finset.Ico 1 (B - 1),
              ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖
          ≤ ∑ j ∈ Finset.Ico 1 (B - 1),
              ((B : ℝ) / 2) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((B : ℝ) / 2) *
              ((∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (j : ℝ)) +
               (∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ((B : ℝ) / 2) * ((1 + Real.log (B : ℝ)) + (1 + Real.log (B : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (B : ℝ) * (1 + Real.log (B : ℝ)) := by ring
    -- Combine j = 0, j = B - 1, and Ico 1 (B - 1)
    have hsplitB :
        ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ =
        (‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ +
         ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖) +
        ∑ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ := by
      have hunion : range B = insert 0 (insert (B - 1) (Finset.Ico 1 (B - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot0 : (0 : ℕ) ∉ insert (B - 1) (Finset.Ico 1 (B - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnotlast : B - 1 ∉ Finset.Ico 1 (B - 1) := by simp
      rw [hunion, Finset.sum_insert hnot0, Finset.sum_insert hnotlast]
      ring
    rw [hsplitB]
    have hQR : (d : ℝ) * (B : ℝ) = (Q : ℝ) := by exact_mod_cast hQ_eq.symm
    have hB_tot : (mainCosetTerm Q M d b + (B : ℝ)) + (B : ℝ) * (1 + Real.log (B : ℝ)) ≤
        mainCosetTerm Q M d b + (B : ℝ) * (3 + Real.log (Q : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ B by positivity]
    calc (d : ℝ) * ((‖_‖ + ‖_‖) + ∑ j ∈ Finset.Ico 1 (B - 1), _)
        ≤ (d : ℝ) * (mainCosetTerm Q M d b + (B : ℝ) * (3 + Real.log (Q : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
      _ = (d : ℝ) * mainCosetTerm Q M d b + (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by
          rw [mul_add, ← mul_assoc, hQR]

lemma divisors_pow_card_le {q : ℕ} (hq : 2 ≤ q) (μ : ℕ) :
    (q ^ μ).divisors.card ≤ (μ * q + 1) ^ (q + 1) := by
  have hqne : q ≠ 0 := by omega
  have hqpow_ne : q ^ μ ≠ 0 := pow_ne_zero μ hqne
  let B := μ * q + 1
  have hfac_lt : ∀ d ∈ (q ^ μ).divisors, ∀ i : Fin (q + 1), d.factorization i.1 < B := by
    intro d hd i
    have hd_dvd : d ∣ q ^ μ := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (by omega) μ))
    have hle := (Nat.factorization_le_iff_dvd hd_ne hqpow_ne).mpr hd_dvd i.1
    rw [Nat.factorization_pow] at hle
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    have hqf_le : q.factorization i.1 ≤ q := by
      by_cases hp : (i.1).Prime
      · have h1 : (i.1) ^ (q.factorization i.1) ∣ q := Nat.ordProj_dvd q i.1
        have h2 : (i.1) ^ (q.factorization i.1) ≤ q := Nat.le_of_dvd (by omega) h1
        have h3 : q.factorization i.1 < (i.1) ^ (q.factorization i.1) :=
          Nat.lt_pow_self hp.one_lt
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime q hp]; omega
    have hmul_le : μ * q.factorization i.1 ≤ μ * q := Nat.mul_le_mul_left μ hqf_le
    omega
  have hcard_le :
      (q ^ μ).divisors.card ≤ Fintype.card (Fin (q + 1) → Fin B) := by
    let emb : (q ^ μ).divisors → (Fin (q + 1) → Fin B) :=
      fun d i => ⟨d.1.factorization i.1, hfac_lt d.1 d.2 i⟩
    have hinj : Function.Injective emb := by
      intro d₁ d₂ heq
      apply Subtype.ext
      have hd1_dvd : d₁.1 ∣ q ^ μ := (Nat.mem_divisors.mp d₁.2).1
      have hd2_dvd : d₂.1 ∣ q ^ μ := (Nat.mem_divisors.mp d₂.2).1
      have hd1_ne : d₁.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd1_dvd (pow_pos (by omega) μ))
      have hd2_ne : d₂.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd2_dvd (pow_pos (by omega) μ))
      have hfac_eq : d₁.1.factorization = d₂.1.factorization := by
        ext p
        by_cases hplt : p < q + 1
        · have h := congrFun heq ⟨p, hplt⟩
          exact congrArg Fin.val h
        · have hzero : ∀ d : ℕ, d ∣ q ^ μ → d ≠ 0 → d.factorization p = 0 := by
            intro d hd hdne
            have hle := (Nat.factorization_le_iff_dvd hdne hqpow_ne).mpr hd p
            rw [Nat.factorization_pow] at hle
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
            have hq0 : q.factorization p = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hpdvd
              have : p ≤ q := Nat.le_of_dvd (by omega) hpdvd
              omega
            rw [hq0, mul_zero] at hle
            omega
          rw [hzero d₁.1 hd1_dvd hd1_ne, hzero d₂.1 hd2_dvd hd2_ne]
      exact Nat.factorization_inj hd1_ne hd2_ne hfac_eq
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hinj
  simpa [B, Fintype.card_pi] using hcard_le

private lemma card_Icc_dvd_le (S : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card : ℝ) ≤
      2 * (S : ℝ) / (v : ℝ) + 1 := by
  set K : ℕ := S / v
  have hsub :
      (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun t : ℤ => (v : ℤ) * t) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs.2 with ⟨t, rfl⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ?_, rfl⟩
    have hvZ : (0 : ℤ) < (v : ℤ) := by omega
    have hK_def : K = S / v := rfl
    have hle_pos : t ≤ (K : ℤ) := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
        omega
      · have htnat : t.toNat * v ≤ S := by
          have : (v : ℤ) * (t.toNat : ℤ) ≤ (S : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]; exact hs.1.2
          have : v * t.toNat ≤ S := by exact_mod_cast this
          linarith
        have hdiv : t.toNat ≤ S / v := Nat.le_div_iff_mul_le (by omega) |>.mpr htnat
        omega
    have hge_neg : -(K : ℤ) ≤ t := by
      rcases le_or_gt 0 t with ht0 | ht0
      · omega
      · have hnt : (-t).toNat * v ≤ S := by
          have : (v : ℤ) * ((-t).toNat : ℤ) ≤ (S : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]; linarith [hs.1.1]
          have : v * (-t).toNat ≤ S := by exact_mod_cast this
          linarith
        have hdiv : (-t).toNat ≤ S / v := Nat.le_div_iff_mul_le (by omega) |>.mpr hnt
        omega
    exact ⟨hge_neg, hle_pos⟩
  have hcard_nat :
      ((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card ≤ 2 * K + 1 := by
    calc _ ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun t : ℤ => (v : ℤ) * t)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_image_le
      _ = 2 * K + 1 := by simp only [Int.card_Icc]; omega
  have hKR : (K : ℝ) ≤ (S : ℝ) / (v : ℝ) := by
    have hvpos : (0 : ℝ) < v := by positivity
    rw [le_div_iff₀ hvpos]
    have hnat : K * v ≤ S := by rw [mul_comm]; exact Nat.mul_div_le S v
    exact_mod_cast hnat
  have hcardR :
      (((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card : ℝ) ≤
        2 * (K : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hmul : 2 * (K : ℝ) ≤ 2 * (S : ℝ) / (v : ℝ) := by
    rw [mul_div_assoc]
    linarith
  linarith

lemma coset_double_sum_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {μ d r S : ℕ}
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hd_dvd : d ∣ q ^ μ) (hd1 : 1 ≤ d) (hr1 : 1 ≤ r)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ μ
    let v := Nat.gcd (2 * r) d
    let w := d / v
    ∑ h ∈ range Q, ∑ k ∈ range Q,
      (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ S
        then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) ≤
      (2 * (S : ℝ) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := by
  intro Q v w
  have hQpos : 0 < Q := pow_pos (by omega) μ
  have hv_dvd_d : v ∣ d := Nat.gcd_dvd_right (2 * r) d
  have hv_dvd_2r : v ∣ 2 * r := Nat.gcd_dvd_left (2 * r) d
  have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv_dvd_d (by omega)
  have hd_eq : d = v * w := (Nat.mul_div_cancel' hv_dvd_d).symm
  have hw_dvd_d : w ∣ d := ⟨v, by linarith⟩
  have hw_dvd_Q : w ∣ Q := dvd_trans hw_dvd_d hd_dvd
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  set g2 := Nat.gcd 2 d
  have hg2_dvd_2 : g2 ∣ 2 := Nat.gcd_dvd_left 2 d
  have hg2_dvd_d : g2 ∣ d := Nat.gcd_dvd_right 2 d
  have hg2_pos : 0 < g2 := Nat.pos_of_dvd_of_pos hg2_dvd_d (by omega)
  have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by norm_num) hg2_dvd_2
  set d₀ := d / g2
  have hd_g2 : d = g2 * d₀ := (Nat.mul_div_cancel' hg2_dvd_d).symm
  have hd₀_dvd_d : d₀ ∣ d := ⟨g2, by linarith⟩
  have hd₀_dvd_Q : d₀ ∣ Q := dvd_trans hd₀_dvd_d hd_dvd
  have hd₀1 : 1 ≤ d₀ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_g2; omega)
  have hw_dvd_d₀ : w ∣ d₀ := by
    have hg2_dvd_v : g2 ∣ v := Nat.dvd_gcd (dvd_mul_of_dvd_left hg2_dvd_2 r) hg2_dvd_d
    rcases hg2_dvd_v with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : g2 * d₀ = g2 * (w * t) := by rw [← hd_g2, hd_eq, ht]; ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  -- Equivalence: d ∣ 2 * (h - k) ↔ h % d₀ = k % d₀
  have hdvd_hk_iff : ∀ h k : ℕ, (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) → k % d₀ = h % d₀ := by
    intro h k hdvd
    set two' := 2 / g2
    have h2_eq : 2 = g2 * two' := (Nat.mul_div_cancel' hg2_dvd_2).symm
    have hcop2 : Nat.Coprime two' d₀ := by
      have h1 : Nat.gcd (g2 * two') (g2 * d₀) = g2 * Nat.gcd two' d₀ := Nat.gcd_mul_left g2 two' d₀
      rw [← h2_eq, ← hd_g2] at h1
      change g2 = g2 * Nat.gcd two' d₀ at h1
      have : Nat.gcd two' d₀ = 1 := by nlinarith
      exact this
    have hdvd' : (d₀ : ℤ) ∣ ((two' : ℤ) * ((h : ℤ) - (k : ℤ))) := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hg2Z : (g2 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg2_pos)
      have h1 : (g2 : ℤ) * ((two' : ℤ) * ((h : ℤ) - (k : ℤ))) = (g2 : ℤ) * ((d₀ : ℤ) * t) := by
        have h2Z : (2 : ℤ) = (g2 : ℤ) * (two' : ℤ) := by exact_mod_cast h2_eq
        have hdZ : (d : ℤ) = (g2 : ℤ) * (d₀ : ℤ) := by exact_mod_cast hd_g2
        calc (g2 : ℤ) * ((two' : ℤ) * ((h : ℤ) - (k : ℤ)))
            = ((g2 : ℤ) * (two' : ℤ)) * ((h : ℤ) - (k : ℤ)) := by ring
          _ = 2 * ((h : ℤ) - (k : ℤ)) := by rw [← h2Z]
          _ = (d : ℤ) * t := ht
          _ = (g2 : ℤ) * ((d₀ : ℤ) * t) := by rw [hdZ]; ring
      exact mul_left_cancel₀ hg2Z h1
    have hcopZ : IsCoprime (d₀ : ℤ) (two' : ℤ) := by
      have hbez := Nat.gcd_eq_gcd_ab two' d₀
      rw [hcop2.gcd_eq_one, Nat.cast_one] at hbez
      exact ⟨Nat.gcdB two' d₀, Nat.gcdA two' d₀, by linarith⟩
    have hdvd_sub : (d₀ : ℤ) ∣ ((h : ℤ) - (k : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd'
    have hmodZ : (k : ℤ) % (d₀ : ℤ) = (h : ℤ) % (d₀ : ℤ) := Int.modEq_iff_dvd.mpr hdvd_sub
    have hmodN : ((k % d₀ : ℕ) : ℤ) = ((h % d₀ : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
    exact_mod_cast hmodN
  -- Map s (with v ∣ s) to the unique residue hsOf s mod w determined by 2*h*r ≡ s (mod d)
  set r' := (2 * r) / v
  have h2r_eq : 2 * r = v * r' := (Nat.mul_div_cancel' hv_dvd_2r).symm
  have hcop_rw : Nat.Coprime r' w := by
    have h1 : Nat.gcd (v * r') (v * w) = v * Nat.gcd r' w := Nat.gcd_mul_left v r' w
    rw [← h2r_eq, ← hd_eq] at h1
    change v = v * Nat.gcd r' w at h1
    have : Nat.gcd r' w = 1 := by nlinarith
    exact this
  let hsOf : ℤ → ℕ := fun s => ((Nat.gcdA r' w * (s / (v : ℤ))) % (w : ℤ)).toNat
  have hsol_w : ∀ (h : ℕ) (s : ℤ), (d : ℤ) ∣ (2 * (h : ℤ) * (r : ℤ) - s) →
      (v : ℤ) ∣ s ∧ h % w = hsOf s % w := by
    intro h s hdvd
    have hv_dvd_s : (v : ℤ) ∣ s := by
      have hv_dvd_dZ : (v : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hv_dvd_d
      have hv_dvd_2hr : (v : ℤ) ∣ (2 * (h : ℤ) * (r : ℤ)) := by
        have h1 : (v : ℤ) ∣ ((2 * r : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hv_dvd_2r
        rcases h1 with ⟨c, hc⟩
        refine ⟨c * (h : ℤ), ?_⟩
        rw [Nat.cast_mul, Nat.cast_ofNat] at hc
        calc 2 * (h : ℤ) * (r : ℤ) = (2 * (r : ℤ)) * (h : ℤ) := by ring
          _ = ((v : ℤ) * c) * (h : ℤ) := by rw [hc]
          _ = (v : ℤ) * (c * (h : ℤ)) := by ring
      have hv_sub : (v : ℤ) ∣ (2 * (h : ℤ) * (r : ℤ) - s) := dvd_trans hv_dvd_dZ hdvd
      have hs_eq : s = 2 * (h : ℤ) * (r : ℤ) - (2 * (h : ℤ) * (r : ℤ) - s) := by ring
      rw [hs_eq]
      exact dvd_sub hv_dvd_2hr hv_sub
    refine ⟨hv_dvd_s, ?_⟩
    set s' : ℤ := s / (v : ℤ)
    have hs_eq : s = (v : ℤ) * s' := (Int.mul_ediv_cancel' hv_dvd_s).symm
    have hw_dvd_rs : (w : ℤ) ∣ ((r' : ℤ) * (h : ℤ) - s') := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hvZ : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (v : ℤ) * ((r' : ℤ) * (h : ℤ) - s') = (v : ℤ) * ((w : ℤ) * t) := by
        have h2rZ : (2 * (r : ℤ)) = (v : ℤ) * (r' : ℤ) := by exact_mod_cast h2r_eq
        have hdZ : (d : ℤ) = (v : ℤ) * (w : ℤ) := by exact_mod_cast hd_eq
        calc (v : ℤ) * ((r' : ℤ) * (h : ℤ) - s')
            = ((v : ℤ) * (r' : ℤ)) * (h : ℤ) - (v : ℤ) * s' := by ring
          _ = 2 * (h : ℤ) * (r : ℤ) - s := by rw [← h2rZ, ← hs_eq]; ring
          _ = (d : ℤ) * t := ht
          _ = (v : ℤ) * ((w : ℤ) * t) := by rw [hdZ]; ring
      exact mul_left_cancel₀ hvZ h1
    have hbez : (r' : ℤ) * Nat.gcdA r' w + (w : ℤ) * Nat.gcdB r' w = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab r' w
      rw [hcop_rw.gcd_eq_one, Nat.cast_one] at h1
      linarith
    have hwZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw1
    have hhsZ : (hsOf s : ℤ) = (Nat.gcdA r' w * s') % (w : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hwZ))
    have hdvd_h : (w : ℤ) ∣ ((h : ℤ) - (hsOf s : ℤ)) := by
      have hm1 : (r' : ℤ) * (h : ℤ) ≡ s' [ZMOD (w : ℤ)] := (Int.modEq_iff_dvd.mpr hw_dvd_rs).symm
      have hm2 : Nat.gcdA r' w * ((r' : ℤ) * (h : ℤ)) ≡ Nat.gcdA r' w * s' [ZMOD (w : ℤ)] :=
        hm1.mul_left _
      have hm3 : (h : ℤ) ≡ Nat.gcdA r' w * ((r' : ℤ) * (h : ℤ)) [ZMOD (w : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-Nat.gcdB r' w * (h : ℤ), ?_⟩
        nlinarith
      have hm4 : Nat.gcdA r' w * s' ≡ (hsOf s : ℤ) [ZMOD (w : ℤ)] := by
        rw [hhsZ]; exact (Int.mod_modEq _ _).symm
      exact (Int.modEq_iff_dvd.mp ((hm3.trans hm2).trans hm4).symm)
    have hmodZ : (hsOf s : ℤ) % (w : ℤ) = (h : ℤ) % (w : ℤ) := Int.modEq_iff_dvd.mpr hdvd_h
    have hmodN : ((hsOf s % w : ℕ) : ℤ) = ((h % w : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
    exact (Nat.cast_inj.mp hmodN).symm
  -- Step 1: Bound double sum by summing over s ∈ goodS := (Icc (-S) S).filter (v ∣ ·)
  set goodS := (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)
  have hby_s :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ S
          then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) ≤
      ∑ s ∈ goodS,
        ∑ h ∈ (range Q).filter (fun h => h % w = hsOf s % w),
          ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
            ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ := by
    have hpoint : ∀ h ∈ range Q, ∀ k ∈ range Q,
        (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ S
          then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) ≤
        ∑ s ∈ goodS,
          (if h % w = hsOf s % w ∧ k % d₀ = h % d₀
            then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) := by
      intro h _ k _
      split_ifs with hcond
      · rcases distMod_le_iff_exists_dvd (by omega : 0 < d) (2 * (h : ℤ) * (r : ℤ)) hcond.2 with
          ⟨s₀, hs₀_mem, hs₀_dvd⟩
        rcases hsol_w h s₀ hs₀_dvd with ⟨hv_s₀, hhw⟩
        have hs₀_good : s₀ ∈ goodS := Finset.mem_filter.mpr ⟨hs₀_mem, hv_s₀⟩
        have hhk : k % d₀ = h % d₀ := hdvd_hk_iff h k hcond.1
        have hsingle := Finset.single_le_sum
          (f := fun s => if h % w = hsOf s % w ∧ k % d₀ = h % d₀
            then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0)
          (fun s _ => by split_ifs <;> positivity) hs₀_good
        simpa only [hhw, hhk, and_self, ite_true] using hsingle
      · exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
    calc _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ s ∈ goodS,
            (if h % w = hsOf s % w ∧ k % d₀ = h % d₀
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) :=
          Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpoint h hh k hk
      _ = ∑ s ∈ goodS, ∑ h ∈ range Q, ∑ k ∈ range Q,
            (if h % w = hsOf s % w ∧ k % d₀ = h % d₀
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) := by
          have hswap1 :
              ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ s ∈ goodS,
                (if h % w = hsOf s % w ∧ k % d₀ = h % d₀
                  then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) =
              ∑ h ∈ range Q, ∑ s ∈ goodS, ∑ k ∈ range Q,
                (if h % w = hsOf s % w ∧ k % d₀ = h % d₀
                  then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap1, Finset.sum_comm]
      _ = ∑ s ∈ goodS,
            ∑ h ∈ (range Q).filter (fun h => h % w = hsOf s % w),
              ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
                ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hhw : h % w = hsOf s % w
          · simp only [hhw, true_and, ite_true, Finset.sum_filter]
          · simp only [hhw, false_and, ite_false, Finset.sum_const_zero]
  -- Step 2: Bound each s ∈ goodS by partitioning C_s into cosets D_res mod d₀
  have hd₀_card : ∀ res ∈ range d₀,
      ((range Q).filter (fun x => x % d₀ = res)).card ≤ Q / d₀ := by
    intro res hres
    have hres_lt : res < d₀ := Finset.mem_range.mp hres
    have hQ_d0 : Q = (Q / d₀) * d₀ := by rw [mul_comm]; exact (Nat.mul_div_cancel' hd₀_dvd_Q).symm
    have hsub : (range Q).filter (fun x => x % d₀ = res) ⊆
        (range (Q / d₀)).image (fun j => j * d₀ + res) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine Finset.mem_image.mpr ⟨x / d₀, Finset.mem_range.mpr ?_, ?_⟩
      · have hdm := Nat.div_add_mod x d₀
        rw [hQ_d0] at hx
        nlinarith
      · have hdm := Nat.div_add_mod x d₀
        rw [hx.2] at hdm
        linarith
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have hQd₀_le : ((Q / d₀ : ℕ) : ℝ) ≤ 2 * (Q : ℝ) / (d : ℝ) := by
    have hdposR : (0 : ℝ) < d := by positivity
    rw [le_div_iff₀ hdposR]
    have hnat : (Q / d₀) * d ≤ 2 * Q := by
      have h1 : (Q / d₀) * d₀ = Q := Nat.div_mul_cancel hd₀_dvd_Q
      have h2 : (Q / d₀) * d = g2 * ((Q / d₀) * d₀) := by rw [hd_g2]; ring
      rw [h2, h1]
      nlinarith
    exact_mod_cast hnat
  have hs_bound : ∀ s ∈ goodS,
      ∑ h ∈ (range Q).filter (fun h => h % w = hsOf s % w),
        ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
          ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ ≤
      (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := by
    intro s _
    set Cs := (range Q).filter (fun h => h % w = hsOf s % w)
    set Rs := (range d₀).filter (fun res => res % w = hsOf s % w)
    have hmaps : ∀ h ∈ Cs, h % d₀ ∈ Rs := by
      intro h hh
      simp only [Cs, Rs, Finset.mem_filter, Finset.mem_range] at hh ⊢
      exact ⟨Nat.mod_lt h (by omega), by rw [Nat.mod_mod_of_dvd h hw_dvd_d₀, hh.2]⟩
    have hfiber_eq : ∀ res ∈ Rs,
        Cs.filter (fun h => h % d₀ = res) = (range Q).filter (fun h => h % d₀ = res) := by
      intro res hres
      simp only [Rs, Finset.mem_filter, Finset.mem_range] at hres
      ext h
      simp only [Cs, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hh; exact ⟨hh.1.1, hh.2⟩
      · intro hh
        refine ⟨⟨hh.1, ?_⟩, hh.2⟩
        rw [← Nat.mod_mod_of_dvd h hw_dvd_d₀, hh.2, hres.2]
    have hpart1 :
        ∑ h ∈ Cs, ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
            ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ =
        ∑ res ∈ Rs,
          (∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun res hres => ?_
      rw [hfiber_eq res hres, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhd : h % d₀ = res := (Finset.mem_filter.mp hh).2
      rw [hhd, Finset.mul_sum]
    have hpart2 :
        ∑ res ∈ Rs, ∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖ ^ 2 =
        ∑ h ∈ Cs, ‖fHat q α μ (h : ℤ)‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun res hres => ?_
      rw [hfiber_eq res hres]
    have hres_le : ∀ res ∈ Rs,
        (∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖) ^ 2 ≤
        (2 * (Q : ℝ) / (d : ℝ)) *
          ∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖ ^ 2 := by
      intro res hres
      have hres_mem : res ∈ range d₀ := (Finset.mem_filter.mp hres).1
      have hcs := sq_sum_le_card_mul_sum_sq
        (s := (range Q).filter (fun x => x % d₀ = res)) (f := fun h => ‖fHat q α μ (h : ℤ)‖)
      have hcard_leR : (((range Q).filter (fun x => x % d₀ = res)).card : ℝ) ≤ 2 * (Q : ℝ) / (d : ℝ) :=
        le_trans (by exact_mod_cast hd₀_card res hres_mem) hQd₀_le
      have hsum_nn : 0 ≤ ∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_trans hcs (mul_le_mul_of_nonneg_right hcard_leR hsum_nn)
    calc ∑ h ∈ Cs, ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
            ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖
        = ∑ res ∈ Rs,
            (∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖) ^ 2 := hpart1
      _ ≤ ∑ res ∈ Rs, (2 * (Q : ℝ) / (d : ℝ)) *
            ∑ h ∈ (range Q).filter (fun x => x % d₀ = res), ‖fHat q α μ (h : ℤ)‖ ^ 2 :=
          Finset.sum_le_sum hres_le
      _ = (2 * (Q : ℝ) / (d : ℝ)) * ∑ h ∈ Cs, ‖fHat q α μ (h : ℤ)‖ ^ 2 := by
          rw [← Finset.mul_sum, hpart2]
      _ ≤ (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) :=
          mul_le_mul_of_nonneg_left (hL2 w (hsOf s) hw_dvd_Q hw1) (by positivity)
  have hfac_nn : 0 ≤ (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := by
    have : 0 ≤ (w : ℝ) ^ (-η₂) := Real.rpow_nonneg (Nat.cast_nonneg w) _
    positivity
  calc _ ≤ ∑ s ∈ goodS,
          ∑ h ∈ (range Q).filter (fun h => h % w = hsOf s % w),
            ∑ k ∈ (range Q).filter (fun k => k % d₀ = h % d₀),
              ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ := hby_s
    _ ≤ ∑ _s ∈ goodS, (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) :=
        Finset.sum_le_sum hs_bound
    _ = (goodS.card : ℝ) * ((2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂))) := by
        simp [nsmul_eq_mul]
    _ ≤ (2 * (S : ℝ) / (v : ℝ) + 1) * ((2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂))) :=
        mul_le_mul_of_nonneg_right (card_Icc_dvd_le S hv1) hfac_nn
    _ = (2 * (S : ℝ) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := by ring

lemma dyadic_mainCosetTerm_bound {Q M d : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hdQ : d ∣ Q) (b : ℤ) :
    let T₀ := Q / (2 * M) + 1
    let J := Nat.log 2 (Q + 1) + 1
    mainCosetTerm Q M d b ≤
      ∑ j ∈ range (J + 1),
        (if distMod d b ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) := by
  intro T₀ J
  set u := distMod d b
  have hu_le_Q : u ≤ Q := by
    have h1 : 2 * u ≤ d := distMod_le_half (by omega) b
    have h2 : d ≤ Q := Nat.le_of_dvd (by omega) hdQ
    omega
  have hT₀_pos : 1 ≤ T₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hterm_nn : ∀ j ∈ range (J + 1),
      (0 : ℝ) ≤ (if u ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) := by
    intro j _; split_ifs <;> positivity
  by_cases hu_small : u ≤ T₀
  · have h0_mem : 0 ∈ range (J + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum hterm_nn h0_mem
    have hcond0 : u ≤ 2 ^ 0 * T₀ := by simpa using hu_small
    rw [if_pos hcond0] at hsingle
    simp only [pow_zero, div_one] at hsingle
    have hm_le : mainCosetTerm Q M d b ≤ (M : ℝ) := mainCosetTerm_le_M Q M d b
    linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  · have hu_gt : T₀ < u := by omega
    have hu_pos : 0 < u := by omega
    set k := u / T₀
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) (by omega)
    set j := Nat.log 2 k + 1
    have hj_mem : j ∈ range (J + 1) := by
      refine Finset.mem_range.mpr ?_
      have hk_le : k ≤ Q + 1 := by
        have h1 : k ≤ u := Nat.div_le_self u T₀
        omega
      have hlog_le : Nat.log 2 k ≤ Nat.log 2 (Q + 1) := Nat.log_mono_right hk_le
      omega
    have hu_le_2j : u ≤ 2 ^ j * T₀ := by
      have hk_lt : k < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) k
      have hu_lt : u < (k + 1) * T₀ := by
        have hdm := Nat.div_add_mod u T₀
        have hmod := Nat.mod_lt u (by omega : 0 < T₀)
        change T₀ * k + u % T₀ = u at hdm
        nlinarith
      have h1 : (k + 1) * T₀ ≤ 2 ^ j * T₀ := Nat.mul_le_mul_right T₀ (by omega)
      omega
    have h2j_T0_le : 2 ^ j * T₀ ≤ 2 * u := by
      have hpow_le : 2 ^ (Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h1 : 2 ^ (Nat.log 2 k) * T₀ ≤ k * T₀ := Nat.mul_le_mul_right T₀ hpow_le
      have h2 : k * T₀ ≤ u := by rw [mul_comm]; exact Nat.mul_div_le u T₀
      have h3 : 2 ^ j = 2 * 2 ^ (Nat.log 2 k) := by rw [pow_succ, mul_comm]
      rw [h3]
      nlinarith
    have hQ_le_2MT0 : Q ≤ 2 * M * T₀ := by
      have hlt : Q < (2 * M) * T₀ := Nat.lt_mul_div_succ Q (by omega : 0 < 2 * M)
      omega
    have hmain_le : mainCosetTerm Q M d b ≤ (2 * (M : ℝ)) / ((2 : ℝ) ^ j) := by
      have hmc : mainCosetTerm Q M d b ≤ (Q : ℝ) / (2 * (u : ℝ)) := by
        unfold mainCosetTerm
        have hu_ne : distMod d b ≠ 0 := Nat.ne_of_gt hu_pos
        rw [if_neg hu_ne]
        exact min_le_right _ _
      have hdiv_le : (Q : ℝ) / (2 * (u : ℝ)) ≤ (2 * (M : ℝ)) / ((2 : ℝ) ^ j) := by
        have hden1 : (0 : ℝ) < 2 * (u : ℝ) := by positivity
        have hden2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have hnat : Q * 2 ^ j ≤ 2 * M * (2 * u) := by
          calc Q * 2 ^ j ≤ (2 * M * T₀) * 2 ^ j := Nat.mul_le_mul_right _ hQ_le_2MT0
            _ = 2 * M * (2 ^ j * T₀) := by ring
            _ ≤ 2 * M * (2 * u) := Nat.mul_le_mul_left _ h2j_T0_le
        have hR : (Q : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (2 * (M : ℝ)) * (2 * (u : ℝ)) := by
          exact_mod_cast hnat
        simpa [Nat.cast_pow] using hR
      exact le_trans hmc hdiv_le
    have hsingle := Finset.single_le_sum hterm_nn hj_mem
    rw [if_pos hu_le_2j] at hsingle
    exact le_trans hmain_le hsingle

lemma linearized_shift_sum_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {μ M r : ℕ}
    (hM : 1 ≤ M) (hMQ : M ≤ q ^ μ) (hr1 : 1 ≤ r)
    {δ₁ C₂ η₂ D : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂) (hD_pos : 0 < D)
    (hL1 : ∑ h ∈ range (q ^ μ), ‖fHat q α μ (h : ℤ)‖ ≤
      (q : ℝ) * ((q ^ μ : ℕ) : ℝ) ^ ((1 - δ₁) / 2))
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ μ
    ‖∑ n ∈ range (M * Q),
        fTrunc q α (2 * μ) ((n + r) ^ 2) * star (fTrunc q α (2 * μ) (n ^ 2))‖ ≤
      (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) +
      ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
         24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 *
           (D / (2 * (r : ℝ))) ^ (-η₂)) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) μ
  have hQ1 : 1 ≤ Q := hQpos
  have hQposR : (0 : ℝ) < Q := by positivity
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
  -- Step 1: L1 squared bound
  have hL1_sq : (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2 ≤
      (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
    have hnn : 0 ≤ ∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2
        ≤ ((q : ℝ) * (Q : ℝ) ^ ((1 - δ₁) / 2)) ^ 2 :=
          pow_le_pow_left₀ hnn hL1 2
      _ = (q : ℝ) ^ 2 * ((Q : ℝ) ^ ((1 - δ₁) / 2)) ^ 2 := by ring
      _ = (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
          congr 1
          rw [← Real.rpow_natCast ((Q : ℝ) ^ ((1 - δ₁) / 2)) 2,
            ← Real.rpow_mul (le_of_lt hQposR)]
          congr 1; push_cast; ring
  have hsum_hk_prod :
      ∑ h ∈ range Q, ∑ k ∈ range Q, ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ =
      (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: Apply linearize_shift_sum and linear_coset_sum_bound
  have hlin := linearize_shift_sum hq α μ M r
  have hsplit :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ∑ n₀ ∈ range Q,
            ‖∑ m ∈ range M,
              eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (m : ℝ) / (Q : ℝ))‖ ≤
      (∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ((Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q : ℝ) *
            mainCosetTerm Q M (Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q) (2 * (h : ℤ) * (r : ℤ)))) +
      (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) := by
    have hpt : ∀ h ∈ range Q, ∀ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ∑ n₀ ∈ range Q,
            ‖∑ m ∈ range M,
              eAdd (((2 * ((h : ℤ) - (k : ℤ)) * (n₀ : ℤ) + 2 * (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (m : ℝ) / (Q : ℝ))‖ ≤
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ((Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q : ℝ) *
            mainCosetTerm Q M (Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q) (2 * (h : ℤ) * (r : ℤ))) +
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) := by
      intro h _ k _
      have hb := linear_coset_sum_bound hQ1 hM (2 * ((h : ℤ) - (k : ℤ))) (2 * (h : ℤ) * (r : ℤ))
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
      linarith
    have hsum1 := Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpt h hh k hk
    simp_rw [Finset.sum_add_distrib] at hsum1
    have herr :
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) ≤
        (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) := by
      have hfac :
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) =
          (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2 * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) := by
        rw [← hsum_hk_prod, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => (Finset.sum_mul _ _ _).symm
      rw [hfac]
      have hrpow : (Q : ℝ) ^ (1 - δ₁) * (Q : ℝ) = (Q : ℝ) ^ (2 - δ₁) := by
        calc (Q : ℝ) ^ (1 - δ₁) * (Q : ℝ)
            = (Q : ℝ) ^ (1 - δ₁) * (Q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Q : ℝ) ^ ((1 - δ₁) + 1) := (Real.rpow_add hQposR _ _).symm
          _ = (Q : ℝ) ^ (2 - δ₁) := by congr 1; ring
      calc (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2 * ((Q : ℝ) * (3 + Real.log (Q : ℝ)))
          ≤ ((q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) :=
            mul_le_mul_of_nonneg_right hL1_sq (by positivity)
        _ = (q : ℝ) ^ 2 * ((Q : ℝ) ^ (1 - δ₁) * (Q : ℝ)) * (3 + Real.log (Q : ℝ)) := by ring
        _ = (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) := by rw [hrpow]
    linarith
  -- Step 3: Decompose main sum over d ∈ Q.divisors
  have hby_d :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ((Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q : ℝ) *
            mainCosetTerm Q M (Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q) (2 * (h : ℤ) * (r : ℤ))) ≤
      ∑ d ∈ Q.divisors, (d : ℝ) *
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
            then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
            else 0) := by
    have hpt : ∀ h ∈ range Q, ∀ k ∈ range Q,
        ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
          ((Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q : ℝ) *
            mainCosetTerm Q M (Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q) (2 * (h : ℤ) * (r : ℤ))) ≤
        ∑ d ∈ Q.divisors,
          (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
            then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
              mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
            else 0) := by
      intro h _ k _
      set d₀ := Int.gcd (2 * ((h : ℤ) - (k : ℤ))) Q
      have hd₀_mem : d₀ ∈ Q.divisors :=
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), Nat.ne_of_gt hQpos⟩
      have hd₀_dvd : (d₀ : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) := Int.gcd_dvd_left _ _
      have hnn_d : ∀ d ∈ Q.divisors,
          (0 : ℝ) ≤ if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
            then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
              mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
            else 0 := by
        intro d _
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (by positivity) (mainCosetTerm_nonneg Q M d _))
        · exact le_rfl
      have hsingle := Finset.single_le_sum hnn_d hd₀_mem
      rw [if_pos hd₀_dvd] at hsingle
      linarith
    calc _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ d ∈ Q.divisors,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
                mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
              else 0) :=
          Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpt h hh k hk
      _ = ∑ d ∈ Q.divisors, ∑ h ∈ range Q, ∑ k ∈ range Q,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
                mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
              else 0) := by
          have hswap1 :
              ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ d ∈ Q.divisors,
                (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
                  then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
                    mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
                  else 0) =
              ∑ h ∈ range Q, ∑ d ∈ Q.divisors, ∑ k ∈ range Q,
                (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
                  then (d : ℝ) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ *
                    mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ)))
                  else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap1, Finset.sum_comm]
      _ = ∑ d ∈ Q.divisors, (d : ℝ) *
            ∑ h ∈ range Q, ∑ k ∈ range Q,
              (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
                then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
                else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
  -- Step 4: Bound each divisor d ∈ Q.divisors by Regime 1 (d ≤ D) + Regime 2 (d > D)
  set T₀ := Q / (2 * M) + 1
  set J := Nat.log 2 (Q + 1) + 1
  have hB1_nn : 0 ≤ D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
    have : 0 ≤ (Q : ℝ) ^ (1 - δ₁) := Real.rpow_nonneg (le_of_lt hQposR) _
    positivity
  have hB2_nn : 0 ≤ 24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 *
      (D / (2 * (r : ℝ))) ^ (-η₂) := by
    have : 0 ≤ (D / (2 * (r : ℝ))) ^ (-η₂) := Real.rpow_nonneg (by positivity) _
    positivity
  have hd_bound : ∀ d ∈ Q.divisors,
      (d : ℝ) * ∑ h ∈ range Q, ∑ k ∈ range Q,
        (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
          then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
          else 0) ≤
      D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) := by
    intro d hd
    have hd_dvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hQpos
    rcases le_or_gt (d : ℝ) D with hd_le | hd_gt
    · -- Regime 1: d ≤ D
      have hinner :
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
              else 0) ≤
          (M : ℝ) * ((q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) := by
        calc _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q,
                ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * (M : ℝ) := by
              refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact mul_le_mul_of_nonneg_left (mainCosetTerm_le_M Q M d _) (by positivity)
              · positivity
          _ = (M : ℝ) * ∑ h ∈ range Q, ∑ k ∈ range Q, ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = (M : ℝ) * (∑ h ∈ range Q, ‖fHat q α μ (h : ℤ)‖) ^ 2 := by rw [hsum_hk_prod]
          _ ≤ (M : ℝ) * ((q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) :=
              mul_le_mul_of_nonneg_left hL1_sq (Nat.cast_nonneg M)
      have hreg1 : (d : ℝ) * ((M : ℝ) * ((q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁))) ≤
          D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
        have hnn : 0 ≤ (M : ℝ) * ((q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) := by
          have : 0 ≤ (Q : ℝ) ^ (1 - δ₁) := Real.rpow_nonneg (le_of_lt hQposR) _
          positivity
        have h1 := mul_le_mul_of_nonneg_right hd_le hnn
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg d)
      linarith
    · -- Regime 2: D < d
      set v := Nat.gcd (2 * r) d
      set w := d / v
      have hv_dvd_d : v ∣ d := Nat.gcd_dvd_right (2 * r) d
      have hv_dvd_2r : v ∣ 2 * r := Nat.gcd_dvd_left (2 * r) d
      have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv_dvd_d (by omega)
      have hv_le_2r : v ≤ 2 * r := Nat.le_of_dvd (by omega) hv_dvd_2r
      have hd_eq_vw : d = v * w := (Nat.mul_div_cancel' hv_dvd_d).symm
      have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq_vw; omega)
      have hw_ge : D / (2 * (r : ℝ)) ≤ (w : ℝ) := by
        have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
        rw [div_le_iff₀ h2r_pos]
        have hvwR : (d : ℝ) = (v : ℝ) * (w : ℝ) := by exact_mod_cast hd_eq_vw
        have hv_leR : (v : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hv_le_2r
        nlinarith [show (0 : ℝ) ≤ w by positivity]
      have hrpow_w : (w : ℝ) ^ (-η₂) ≤ (D / (2 * (r : ℝ))) ^ (-η₂) := by
        have hbase_pos : 0 < D / (2 * (r : ℝ)) := by positivity
        rw [Real.rpow_neg (Nat.cast_nonneg w), Real.rpow_neg (le_of_lt hbase_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
          (Real.rpow_le_rpow (le_of_lt hbase_pos) hw_ge (le_of_lt hη₂))
      have hMT0_le : (M : ℝ) * (T₀ : ℝ) ≤ 2 * (Q : ℝ) := by
        have hnat1 : M * (Q / (2 * M)) ≤ Q := by
          have h1 : (2 * M) * (Q / (2 * M)) ≤ Q := Nat.mul_div_le Q (2 * M)
          nlinarith
        have hnat2 : M * T₀ ≤ 2 * Q := by
          have hMQ' : M ≤ Q := hMQ
          change M * (Q / (2 * M) + 1) ≤ 2 * Q
          rw [mul_add, mul_one]
          linarith
        exact_mod_cast hnat2
      -- Apply dyadic decomposition and swap sums
      have hdyad :
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
              else 0) ≤
          ∑ j ∈ range (J + 1), ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
            ∑ h ∈ range Q, ∑ k ∈ range Q,
              (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) := by
        have hpt : ∀ h ∈ range Q, ∀ k ∈ range Q,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
              else 0) ≤
            ∑ j ∈ range (J + 1),
              (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
                else 0) := by
          intro h _ k _
          split_ifs with hdvd
          · have hdb := dyadic_mainCosetTerm_bound hQ1 hM hd1 hd_dvd (2 * (h : ℤ) * (r : ℤ))
            have hmul := mul_le_mul_of_nonneg_left hdb
              (by positivity : 0 ≤ ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
            rw [Finset.mul_sum] at hmul
            refine le_trans hmul (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hdvd, true_and]
            split_ifs <;> ring
          · refine Finset.sum_nonneg fun j _ => ?_
            simp only [hdvd, false_and, ite_false, le_refl]
        calc _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ j ∈ range (J + 1),
                (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                  then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
                  else 0) :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpt h hh k hk
          _ = ∑ j ∈ range (J + 1), ∑ h ∈ range Q, ∑ k ∈ range Q,
                (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                  then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
                  else 0) := by
              have hswap1 :
                  ∑ h ∈ range Q, ∑ k ∈ range Q, ∑ j ∈ range (J + 1),
                    (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                      then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
                      else 0) =
                  ∑ h ∈ range Q, ∑ j ∈ range (J + 1), ∑ k ∈ range Q,
                    (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                      then ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖)
                      else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              rw [hswap1, Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
      -- Bound each j ∈ range (J + 1) using coset_double_sum_bound
      have hj_bound : ∀ j ∈ range (J + 1),
          (d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
            ∑ h ∈ range Q, ∑ k ∈ range Q,
              (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0)) ≤
          24 * C₂ * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) := by
        intro j _
        have hcds := coset_double_sum_bound hq α (S := 2 ^ j * T₀) hC₂ hd_dvd hd1 hr1 hL2
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have hd_posR : (0 : ℝ) < d := by positivity
        have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
        have h2jT0_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j * (T₀ : ℝ) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ (T₀ : ℝ) := by
            have : 1 ≤ T₀ := Nat.succ_le_succ (Nat.zero_le _)
            exact_mod_cast this
          nlinarith
        have hcoef1 : 2 * (((2 ^ j * T₀ : ℕ) : ℝ)) / (v : ℝ) + 1 ≤ 3 * ((2 : ℝ) ^ j * (T₀ : ℝ)) := by
          have hcast : ((2 ^ j * T₀ : ℕ) : ℝ) = (2 : ℝ) ^ j * (T₀ : ℝ) := by push_cast; ring
          rw [hcast]
          have hdiv_le : 2 * ((2 : ℝ) ^ j * (T₀ : ℝ)) / (v : ℝ) ≤ 2 * ((2 : ℝ) ^ j * (T₀ : ℝ)) :=
            div_le_self (by positivity) hv_ge1
          linarith
        have hcoef2 : (d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
            ((2 * (((2 ^ j * T₀ : ℕ) : ℝ)) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ)))) ≤
            24 * (Q : ℝ) ^ 2 := by
          have hd_cancel : (d : ℝ) * (2 * (Q : ℝ) / (d : ℝ)) = 2 * (Q : ℝ) := by
            field_simp [ne_of_gt hd_posR]
          have h2j_cancel : ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (3 * ((2 : ℝ) ^ j * (T₀ : ℝ))) =
              6 * ((M : ℝ) * (T₀ : ℝ)) := by
            field_simp [ne_of_gt h2j_pos]; ring
          calc (d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
                  ((2 * (((2 ^ j * T₀ : ℕ) : ℝ)) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ))))
              = ((d : ℝ) * (2 * (Q : ℝ) / (d : ℝ))) *
                  (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (((2 ^ j * T₀ : ℕ) : ℝ)) / (v : ℝ) + 1)) := by ring
            _ = (2 * (Q : ℝ)) *
                  (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (((2 ^ j * T₀ : ℕ) : ℝ)) / (v : ℝ) + 1)) := by
                rw [hd_cancel]
            _ ≤ (2 * (Q : ℝ)) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) * (3 * ((2 : ℝ) ^ j * (T₀ : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoef1 (by positivity)) (by positivity)
            _ = (2 * (Q : ℝ)) * (6 * ((M : ℝ) * (T₀ : ℝ))) := by rw [h2j_cancel]
            _ ≤ (2 * (Q : ℝ)) * (6 * (2 * (Q : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMT0_le (by norm_num)) (by positivity)
            _ = 24 * (Q : ℝ) ^ 2 := by ring
        have hCw_nn : 0 ≤ C₂ * (w : ℝ) ^ (-η₂) :=
          mul_nonneg hC₂ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
        have hstep1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcds (by positivity : 0 ≤ (2 * (M : ℝ)) / ((2 : ℝ) ^ j)))
          (Nat.cast_nonneg d)
        have hreord :
            (d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
              ((2 * ((2 ^ j * T₀ : ℕ) : ℝ) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)))) =
            ((d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
              ((2 * ((2 ^ j * T₀ : ℕ) : ℝ) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ))))) *
              (C₂ * (w : ℝ) ^ (-η₂)) := by ring
        calc _ ≤ ((d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
                  ((2 * ((2 ^ j * T₀ : ℕ) : ℝ) / (v : ℝ) + 1) * (2 * (Q : ℝ) / (d : ℝ))))) *
                  (C₂ * (w : ℝ) ^ (-η₂)) := by rw [← hreord]; exact hstep1
          _ ≤ (24 * (Q : ℝ) ^ 2) * (C₂ * (w : ℝ) ^ (-η₂)) :=
              mul_le_mul_of_nonneg_right hcoef2 hCw_nn
          _ ≤ (24 * (Q : ℝ) ^ 2) * (C₂ * (D / (2 * (r : ℝ))) ^ (-η₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_w hC₂) (by positivity)
          _ = 24 * C₂ * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) := by ring
      have hreg2 :
          (d : ℝ) * ∑ h ∈ range Q, ∑ k ∈ range Q,
            (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
              then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
              else 0) ≤
          24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) := by
        calc _ ≤ (d : ℝ) * ∑ j ∈ range (J + 1), ((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
                ∑ h ∈ range Q, ∑ k ∈ range Q,
                  (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                    then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0) :=
              mul_le_mul_of_nonneg_left hdyad (Nat.cast_nonneg d)
          _ = ∑ j ∈ range (J + 1), (d : ℝ) * (((2 * (M : ℝ)) / ((2 : ℝ) ^ j)) *
                ∑ h ∈ range Q, ∑ k ∈ range Q,
                  (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ))) ∧ distMod d (2 * (h : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀
                    then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ else 0)) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _j ∈ range (J + 1), 24 * C₂ * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) :=
              Finset.sum_le_sum hj_bound
          _ = ((J + 1 : ℕ) : ℝ) * (24 * C₂ * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂)) := by
              simp [nsmul_eq_mul]
          _ = 24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) := by
              have hJ1 : J + 1 = Nat.log 2 (Q + 1) + 2 := by omega
              rw [hJ1]; ring
      linarith
  -- Step 5: Combine all divisors using divisors_pow_card_le
  have hdiv_card : (Q.divisors.card : ℝ) ≤ ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) := by
    exact_mod_cast divisors_pow_card_le hq μ
  have hmain_tot :
      ∑ d ∈ Q.divisors, (d : ℝ) *
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          (if (d : ℤ) ∣ (2 * ((h : ℤ) - (k : ℤ)))
            then ‖fHat q α μ (h : ℤ)‖ * ‖fHat q α μ (k : ℤ)‖ * mainCosetTerm Q M d (2 * (h : ℤ) * (r : ℤ))
            else 0) ≤
      ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
         24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂)) := by
    calc _ ≤ ∑ _d ∈ Q.divisors,
            (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
             24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂)) :=
          Finset.sum_le_sum hd_bound
      _ = (Q.divisors.card : ℝ) *
            (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
             24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv_card (add_nonneg hB1_nn hB2_nn)
  linarith

end

end MauduitRivat2009
