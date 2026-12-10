import Conjectures.Goldbach.KcTargetThm12Existence.InteriorBrun
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorArithmetic

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset KcSieveParameters
open Filter

variable {ζ : ℝ}

/-- The uniform interval Chebyshev estimate supplied by the zero-free input. -/
def ProgressionEstimate (C : ℝ) : Prop :=
  ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
    n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2

/-- The weighted interval sieve at the same depth as the pure sieve. -/
theorem sieveP_main {A : ℝ} (C : ℝ) (hCpos : 0 ≤ C) (hC : ProgressionEstimate C)
    (N : ℕ) (E : Estimates ζ (1 / 250) A N)
    (herr : (C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ)) *
      (zz ζ N + 2 * Real.log (N : ℝ) + 2) ^ (rank ζ (Real.log (N : ℝ)) + 1) ≤
      (N : ℝ) ^ (51 / 100 : ℝ))
    (a h n₁ m : ℕ) (ha : 1 ≤ a)
    (hapf : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hh : 1 ≤ h) (hhle : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50)) (hhN : Nat.Coprime h N)
    (hhpf : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hn : n₁ ≤ m + 1) (ham : a * m ≤ N) :
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * V1 ζ N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          Real.exp (-depth ζ (Real.log (N : ℝ))) + (N : ℝ) ^ ((51 : ℝ) / 100) := by
  let L := Real.log (N : ℝ)
  let R := rank ζ L
  let G := depth ζ L
  have hL1 : 1 ≤ L := E.log_large
  have hN2 := E.large
  have hz0 : (0 : ℝ) ≤ zz ζ N := Real.exp_nonneg _
  have hPA (p : ℕ) (hp : p ∈ PA ζ N a) : p.Prime ∧ p ≤ N := by
    obtain ⟨hp, -, -, hple⟩ := sieveM_mem_PA hp
    exact ⟨hp, by exact_mod_cast hple.trans E.cutoff_le_N⟩
  have hg0 : ∀ l ∈ PA ζ N a, (0 : ℝ) ≤ 1 / ((l : ℝ) - 1) := by
    intro l hl
    have hp : (2 : ℝ) ≤ l := by exact_mod_cast (hPA l hl).1.two_le
    exact div_nonneg zero_le_one (by linarith)
  have hGsum : ∑ l ∈ PA ζ N a, (1 : ℝ) / ((l : ℝ) - 1) ≤ G := E.density _ hPA
  have hR16 : 16 * G ≤ (R : ℝ) := E.rank_lower
  have hG0 : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans hL1) _
  have hGR : 2 * G ≤ (R : ℝ) + 2 := by linarith
  have hX0 : (0 : ℝ) ≤ ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) := by positivity
  have hr0 : (0 : ℝ) ≤ C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
      Real.log (N : ℝ) := by
    have hL0 := zero_le_one.trans E.log_large
    positivity
  have hah : Nat.Coprime a h := by
    apply Nat.coprime_of_dvd
    intro k hk hka hkh
    have h1 := hapf k (Nat.mem_primeFactors.mpr ⟨hk, hka, by omega⟩)
    have h2 := hhpf k (Nat.mem_primeFactors.mpr ⟨hk, hkh, by omega⟩)
    linarith
  have hlevel : ∀ T : Finset ℕ, T ⊆ PA ζ N a → T.card ≤ R + 1 →
      |(∑ q ∈ ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * q)), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * ∏ l ∈ T, (1 / ((l : ℝ) - 1))| ≤
      C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) := by
    intro T hT hcard
    have hTm : ∀ l ∈ T, l ≤ Nat.floor (zz ζ N) ∧ l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N :=
      fun l hl => sieveP_mem_PA.mp (hT hl)
    have hTz : ∀ l ∈ T, (l : ℝ) ≤ zz ζ N := fun l hl =>
      le_trans (Nat.cast_le.mpr (hTm l hl).1) (Nat.floor_le hz0)
    have hTh : ∀ l ∈ T, ¬ l ∣ h := by
      intro l hl hdvd
      have h1 := hhpf l (Nat.mem_primeFactors.mpr ⟨(hTm l hl).2.1, hdvd, by omega⟩)
      have h2 := hTz l hl
      linarith
    have hM : h * ∏ l ∈ T, l ≤ N :=
      E.modulus_le h (23 / 50) (by norm_num) hhle T hTz hcard
    have hlev := sieveP_level C hC N a h n₁ m hN2 ha hh hn ham T
      (fun l hl => (hTm l hl).2.1) (fun l hl => (hTm l hl).2.2.1)
      (fun l hl => (hTm l hl).2.2.2) hTh hah hhN.symm hM
    have hset : ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * q)) =
        (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q) := by
      ext q
      simp only [Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨⟨hq, hp, hqN, hd⟩, hsub⟩
        exact ⟨hq, hp, hqN, hd, fun l hl => (hsub hl).2⟩
      · rintro ⟨hq, hp, hqN, hd, hall⟩
        exact ⟨⟨hq, hp, hqN, hd⟩, fun l hl => ⟨hT hl, hall l hl⟩⟩
    rw [hset]
    exact hlev
  have hbrun := brun_pure (ι := ℕ)
    ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q))
    (fun q => Real.log (q : ℝ)) (fun q _ => Real.log_natCast_nonneg q)
    (PA ζ N a) (fun q => (PA ζ N a).filter (fun l => l ∣ N - a * q))
    (fun q _ => Finset.filter_subset _ _)
    (fun l => 1 / ((l : ℝ) - 1)) hg0
    (((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ)) hX0 R
    (C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ)) hr0
    hlevel G hGsum hGR
  have hS : (∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) =
      ∑ q ∈ ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => (PA ζ N a).filter (fun l => l ∣ N - a * q) = ∅), Real.log (q : ℝ) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨hq, hp, hqN, hd, hall⟩
      exact ⟨⟨hq, hp, hqN, hd⟩, fun l hl => hall l hl⟩
    · rintro ⟨⟨hq, hp, hqN, hd⟩, hall⟩
      exact ⟨hq, hp, hqN, hd, fun l hl => @hall l hl⟩
  have hV : V1 ζ N a = ∏ l ∈ PA ζ N a, (1 - 1 / ((l : ℝ) - 1)) := rfl
  rw [hS, hV]
  refine le_trans hbrun (add_le_add ?_ ?_)
  · calc
      _ = ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          (3 * (G ^ (R + 1) / ((R + 1).factorial : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left E.factorial_tail hX0
  · have hcard : ((PA ζ N a).card : ℝ) + 1 ≤ zz ζ N + 2 := by
      have h1 : (PA ζ N a).card ≤ Nat.floor (zz ζ N) + 1 := by
        unfold PA
        exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range _))
      have h2 : ((PA ζ N a).card : ℝ) ≤ (Nat.floor (zz ζ N) : ℝ) + 1 := by exact_mod_cast h1
      exact (by linarith [Nat.floor_le hz0])
    refine (mul_le_mul_of_nonneg_left ?_ hr0).trans herr
    exact pow_le_pow_left₀ (by positivity) (hcard.trans (by linarith)) _

theorem eventually_sieveP (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (A C : ℝ) (hC0 : 0 ≤ C)
    (hC : ProgressionEstimate C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a h n₁ m : ℕ,
      1 ≤ a → (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N) →
      1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ (23 / 50 : ℝ) → Nat.Coprime h N →
      (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      n₁ ≤ m + 1 → a * m ≤ N →
      |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * V1 ζ N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
        (Real.log (N : ℝ)) ^ (-A) + (N : ℝ) ^ (51 / 100 : ℝ) := by
  have hTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE := eventually_estimates (ν := 1 / 250) hζ₀ hζ₁ (by norm_num) A
  have herr := hTrend.eventually (eventually_weighted_rank_error
    (ν := 1 / 250) (μ := 3 / 500) hζ₀ hζ₁ (by norm_num) (by norm_num) C hC0)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hE.and herr)
  refine ⟨N₀, fun N hN a h n₁ m ha hap hh hhle hhN hhp hnm ham => ?_⟩
  obtain ⟨E, herr⟩ := hN₀ N hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := E.large; omega)
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hnum : (1 / 2 + 1 / 250 + 3 / 500 : ℝ) = 51 / 100 := by norm_num
  have hx : Real.exp ((1 / 2 + 1 / 250 + 3 / 500 : ℝ) * Real.log (N : ℝ)) =
      (N : ℝ) ^ (51 / 100 : ℝ) := by
    rw [hnum, Real.rpow_def_of_pos hNpos, mul_comm]
  rw [hx, ← hsqrt] at herr
  exact (sieveP_main C hC0 hC N E herr a h n₁ m ha hap hh hhle hhN hhp hnm ham).trans
    (add_le_add (mul_le_mul_of_nonneg_left E.logarithmic_tail (by positivity)) le_rfl)

end KcSieveInterior
