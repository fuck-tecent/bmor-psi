import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearPoisson

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Exact Van der Corput / Lemma 3 hypotheses (matching `VanDerCorput.lean`) -/

def phiOrderBR (ε : ℝ) : ℕ := ⌈2 / ε⌉₊ + 4

def phiSumBR (r : ℕ) (M t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (3 * ⌈M⌉₊), (phiWeight r M (m : ℝ) : ℂ) * eC (t / (m : ℝ))

def Lemma3TrivProp : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M T t : ℝ), 2 ≤ M → M ^ (1 + ε) ≤ T → T < t → t ≤ 2 * T →
        ‖phiSumBR (phiOrderBR ε) M t‖ ≤ C * (Real.sqrt (T / M) + 1 / M)

def Lemma3PoissonProp : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M T : ℝ), 2 ≤ M → M ^ (1 + ε) ≤ T →
        ∃ b : ℝ → ℕ → ℂ,
          (∀ t ∈ Set.Ioc T (2 * T),
            ∀ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊, ‖b t ℓ‖ ≤ C) ∧
          (∀ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊,
            ∀ t₁ t₂ : ℝ, T < t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * T →
              ‖b t₂ ℓ - b t₁ ℓ‖ ≤ C * (t₂ - t₁) / T) ∧
          (∀ t ∈ Set.Ioc T (2 * T),
            ‖phiSumBR (phiOrderBR ε) M t -
              ((Real.sqrt (M ^ 3 / T) : ℝ) : ℂ) *
                ∑ ℓ ∈ Finset.Ioc ⌊T / (5 * M ^ 2)⌋₊ ⌊5 * T / M ^ 2⌋₊,
                  b t ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * t))‖ ≤ C / M)

def Vdc4SqrtProp : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c α : ℝ) (K K₁ : ℕ), 0 < c → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      ‖∑ k ∈ Finset.Ioc K K₁, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
        C * (((Real.sqrt c / Real.sqrt (K : ℝ)) ^ ((1 : ℝ) / 14)) * ((K : ℝ) ^ ((11 : ℝ) / 14)) +
             (K : ℝ) * ((Real.sqrt c / Real.sqrt (K : ℝ)) ^ (-(1 : ℝ) / 2)))

/-! ### 2. Basic helpers for `phiSumBR` and dyadic splitting -/

lemma phiSumBR_neg (r : ℕ) (M t : ℝ) :
    phiSumBR r M (-t) = starRingEnd ℂ (phiSumBR r M t) := by
  unfold phiSumBR
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eC, neg_div]

lemma norm_phiSumBR_zero_le {r M : ℕ} (hr : 1 ≤ r) :
    ‖phiSumBR r (M : ℝ) 0‖ ≤ 3 * (M : ℝ) := by
  unfold phiSumBR
  have hp := phiUnit_props hr
  have hceil : ⌈(M : ℝ)⌉₊ = M := Nat.ceil_natCast M
  rw [hceil]
  calc ‖∑ m ∈ Finset.Icc 1 (3 * M), (phiWeight r (M : ℝ) (m : ℝ) : ℂ) * eC (0 / (m : ℝ))‖
      ≤ ∑ m ∈ Finset.Icc 1 (3 * M), ‖(phiWeight r (M : ℝ) (m : ℝ) : ℂ) * eC (0 / (m : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (3 * M), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold phiWeight
        rw [abs_of_nonneg (hp.1 _)]
        exact hp.2.1 _
    _ = 3 * (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        push_cast; ring

lemma sum_Icc_two_eq_sum_dyadic {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    ∑ k ∈ Finset.Icc 2 N, f k =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ k ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) N), f k := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (Nat.log 2 N + 1) : Set ℕ)
      (fun j => Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) N)) := by
    intro i _ j _ hij
    change Disjoint (Finset.Ioc (2 ^ i) (min (2 * 2 ^ i) N))
      (Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) N))
    rw [Finset.disjoint_left]
    intro k hki hkj
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp hki
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hkj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
        calc 2 * 2 ^ i = 2 ^ (i + 1) := by ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      have : k ≤ 2 * 2 ^ i := hi2.trans (min_le_left _ _)
      omega
    · have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
        calc 2 * 2 ^ j = 2 ^ (j + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      have : k ≤ 2 * 2 ^ j := hj2.trans (min_le_left _ _)
      omega
  have hunion : (Finset.range (Nat.log 2 N + 1)).biUnion
      (fun j => Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) N)) = Finset.Icc 2 N := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨j, _, hk1, hk2⟩
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      exact ⟨by omega, hk2.trans (min_le_right _ _)⟩
    · rintro ⟨hk2, hkN⟩
      let j := Nat.log 2 (k - 1)
      refine ⟨j, ?_, ?_, le_min ?_ hkN⟩
      · have : j ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
        omega
      · have hle : 2 ^ j ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      · have hlt : k - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two (k - 1)
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega
  rw [← hunion, Finset.sum_biUnion hdisj]

/-! ### 3. Cauchy-Schwarz, smoothing, diagonal bound, and circle method reduction -/

lemma cauchy_schwarz_smooth_S {M N H' r_φ : ℕ} (hM : 1 ≤ M) (_hN : 1 ≤ N) (hr : 1 ≤ r_φ)
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (ξ : ℝ) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    let S : ℂ := ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
      ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
    let T_diag : ℂ := ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
        else 0
    let T_pos : ℂ := ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0
    (M : ℝ) * ‖S‖ ^ 2 ≤ ‖T_diag‖ + 2 * ‖T_pos‖ := by
  intro Hset S T_diag T_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let g : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
    ((b n / (n : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
  have hS_eq : S = ∑ m ∈ Finset.Ioc M (2 * M), ((a m / (m : ℝ) : ℝ) : ℂ) * g m := by
    dsimp [S, g]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast; ring
  have hnorm_S : ‖S‖ ≤ ∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| * ‖g m‖ := by
    rw [hS_eq]
    calc ‖∑ m ∈ Finset.Ioc M (2 * M), ((a m / (m : ℝ) : ℝ) : ℂ) * g m‖
        ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖((a m / (m : ℝ) : ℝ) : ℂ) * g m‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| * ‖g m‖ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs : ‖S‖ ^ 2 ≤
      (∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| ^ 2) *
      (∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2) := by
    calc ‖S‖ ^ 2
        ≤ (∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| * ‖g m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_S 2
      _ ≤ (∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| ^ 2) *
          (∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfirst : ∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| ^ 2 ≤ 1 / (M : ℝ) := by
    calc ∑ m ∈ Finset.Ioc M (2 * M), |a m / (m : ℝ)| ^ 2
        ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (1 / (M : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : (M : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
          rw [abs_div, abs_of_pos (lt_trans hMpos hmM), div_pow]
          have ha2 : |a m| ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (ha m) 2; simpa using this
          calc |a m| ^ 2 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by gcongr
            _ ≤ 1 / (M : ℝ) ^ 2 := by gcongr
      _ = (M : ℝ) * (1 / (M : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have : 2 * M - M = M := by omega
          rw [this]
      _ = 1 / (M : ℝ) := by field_simp [hMpos.ne']
  have hM_sq : (M : ℝ) * ‖S‖ ^ 2 ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2 := by
    have h1 : ‖S‖ ^ 2 ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hfirst (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hMpos.le
    have hsimp : (M : ℝ) * (1 / (M : ℝ) * ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2) =
        ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2 := by field_simp [hMpos.ne']
    rwa [hsimp] at h2
  have hp := phiUnit_props hr
  have hceil : ⌈(M : ℝ)⌉₊ = M := Nat.ceil_natCast M
  have hsmooth : ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊), phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 := by
    have hsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊) := by
      intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      rw [hceil]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq_on : ∑ m ∈ Finset.Ioc M (2 * M), ‖g m‖ ^ 2 =
        ∑ m ∈ Finset.Ioc M (2 * M), phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      have hphi1 : phiWeight r_φ (M : ℝ) (m : ℝ) = 1 := by
        unfold phiWeight
        refine hp.2.2.1 _ ?_ ?_
        · rw [one_le_div hMpos]; exact_mod_cast h1.le
        · rw [div_le_iff₀ hMpos]; have : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
          linarith
      rw [hphi1, one_mul]
    rw [heq_on]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (hp.1 _) (sq_nonneg _)
  let T_full : ℂ := ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
    ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
      ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
        phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
  have hTfull_eq : ((∑ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊),
      phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 : ℝ) : ℂ) = T_full := by
    rw [Complex.ofReal_sum]
    have hnorm_sq : ∀ m : ℕ, ((phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 : ℝ) : ℂ) =
        (phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) * (g m * starRingEnd ℂ (g m)) := by
      intro m; rw [Complex.ofReal_mul]; congr 1; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq]
    have hconj_g : ∀ m : ℕ, starRingEnd ℂ (g m) =
        ∑ n₂ ∈ Finset.Ioc N (2 * N), ∑ h₂ ∈ Hset,
          ((b n₂ / (n₂ : ℝ) : ℝ) : ℂ) * eC (-(h₂ : ℝ) * ξ / ((m : ℝ) * (n₂ : ℝ))) := by
      intro m; dsimp [g]; rw [map_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_eC]; congr 1; ring
    have hexpand : ∀ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊),
        (phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) * (g m * starRingEnd ℂ (g m)) =
        ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
              ((phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) *
                eC ((((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ) / (m : ℝ))) := by
      intro m _
      rw [hconj_g m]
      dsimp [g]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun h₁ _ =>
        Finset.sum_congr rfl fun h₂ _ => ?_
      have hphase : ((h₁ : ℝ) * ξ / ((m : ℝ) * (n₁ : ℝ))) +
          (-(h₂ : ℝ) * ξ / ((m : ℝ) * (n₂ : ℝ))) =
          (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ) / (m : ℝ) := by ring
      have he : eC ((h₁ : ℝ) * ξ / ((m : ℝ) * (n₁ : ℝ))) *
          eC (-(h₂ : ℝ) * ξ / ((m : ℝ) * (n₂ : ℝ))) =
          eC ((((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ) / (m : ℝ)) := by
        rw [← eC_add, hphase]
      calc (phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) *
            (((b n₁ / (n₁ : ℝ) : ℝ) : ℂ) * eC ((h₁ : ℝ) * ξ / ((m : ℝ) * (n₁ : ℝ))) *
              (((b n₂ / (n₂ : ℝ) : ℝ) : ℂ) * eC (-(h₂ : ℝ) * ξ / ((m : ℝ) * (n₂ : ℝ)))))
          = (((b n₁ / (n₁ : ℝ) : ℝ) : ℂ) * ((b n₂ / (n₂ : ℝ) : ℝ) : ℂ)) *
            ((phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) *
              (eC ((h₁ : ℝ) * ξ / ((m : ℝ) * (n₁ : ℝ))) *
                eC (-(h₂ : ℝ) * ξ / ((m : ℝ) * (n₂ : ℝ))))) := by ring
        _ = ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            ((phiWeight r_φ (M : ℝ) (m : ℝ) : ℂ) *
              eC ((((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ) / (m : ℝ))) := by
            rw [he]; push_cast; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Finset.mul_sum]; rfl
  let T_neg : ℂ := ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
    ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
      if h₁ * (n₂ : ℤ) < h₂ * (n₁ : ℤ) then
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
          phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
      else 0
  have hsplit : T_full = T_diag + T_pos + T_neg := by
    dsimp [T_full, T_diag, T_pos, T_neg]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ =>
      Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn₁).1
    have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn₂).1
    rcases lt_trichotomy (h₁ * (n₂ : ℤ)) (h₂ * (n₁ : ℤ)) with hlt | heq | hgt
    · have hne : ¬ h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) := ne_of_lt hlt
      have hngt : ¬ h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) := not_lt_of_gt hlt
      simp [hlt, hne, hngt]
    · have hzero : ((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ = 0 := by
        have hR : (h₁ : ℝ) * (n₂ : ℝ) = (h₂ : ℝ) * (n₁ : ℝ) := by exact_mod_cast heq
        have hsub0 : (h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ) = 0 := by
          rw [sub_eq_zero, div_eq_div_iff hn₁pos.ne' hn₂pos.ne']; exact hR
        rw [hsub0, zero_mul]
      simp [heq, hzero]
    · have hne : ¬ h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) := ne_of_gt hgt
      have hnlt : ¬ h₁ * (n₂ : ℤ) < h₂ * (n₁ : ℤ) := not_lt_of_gt hgt
      simp [hgt, hne, hnlt]
  have hTneg_conj : T_neg = starRingEnd ℂ T_pos := by
    dsimp [T_neg, T_pos]
    rw [map_sum]
    conv_rhs => arg 2; ext n₁; rw [map_sum]
    conv_rhs => arg 2; ext n₁; arg 2; ext n₂; rw [map_sum]
    conv_rhs => arg 2; ext n₁; arg 2; ext n₂; arg 2; ext h₁; rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    split_ifs with hlt
    · rw [map_mul, Complex.conj_ofReal, ← phiSumBR_neg]
      have h1 : b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) = b n₂ * b n₁ / ((n₂ : ℝ) * (n₁ : ℝ)) := by ring
      have h2 : ((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ =
          -(((h₂ : ℝ) / (n₂ : ℝ) - (h₁ : ℝ) / (n₁ : ℝ)) * ξ) := by ring
      rw [h1, h2, neg_neg]
    · simp
  have hnorm_Tfull : ∑ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊),
      phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 = ‖T_full‖ := by
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊),
        phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (hp.1 _) (sq_nonneg _)
    rw [← hTfull_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc (M : ℝ) * ‖S‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 (3 * ⌈(M : ℝ)⌉₊), phiWeight r_φ (M : ℝ) (m : ℝ) * ‖g m‖ ^ 2 :=
        hM_sq.trans hsmooth
    _ = ‖T_full‖ := hnorm_Tfull
    _ = ‖T_diag + T_pos + starRingEnd ℂ T_pos‖ := by rw [hsplit, hTneg_conj]
    _ ≤ ‖T_diag + T_pos‖ + ‖starRingEnd ℂ T_pos‖ := norm_add_le _ _
    _ ≤ ‖T_diag‖ + ‖T_pos‖ + ‖T_pos‖ := by
        rw [Complex.norm_conj]
        linarith [norm_add_le T_diag T_pos]
    _ = ‖T_diag‖ + 2 * ‖T_pos‖ := by ring

lemma diag_term_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N H' r_φ : ℕ) (b : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → 1 ≤ H' → 1 ≤ r_φ → (∀ n, |b n| ≤ 1) →
      let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
      ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
          else 0‖ ≤
        C * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ η := by
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow η hη
  refine ⟨6 * Cτ, by positivity, fun M N H' r_φ b hM hN hH' hr hb => ?_⟩
  intro Hset
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hH'pos : (0 : ℝ) < (H' : ℝ) := by exact_mod_cast hH'
  have hHset_card : (Hset.card : ℝ) ≤ 2 * (H' : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc 1 H').image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 H').image (fun k : ℕ => -(k : ℤ)) := by
      intro z hz
      obtain ⟨hzI, hz0⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzI
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · right; exact ⟨(-z).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · left; exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hc : Hset.card ≤ H' + H' := by
      calc Hset.card
          ≤ ((Finset.Icc 1 H').image (fun k : ℕ => (k : ℤ))).card +
            ((Finset.Icc 1 H').image (fun k : ℕ => -(k : ℤ))).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ (Finset.Icc 1 H').card + (Finset.Icc 1 H').card :=
            (add_le_add Finset.card_image_le Finset.card_image_le)
        _ = H' + H' := by simp [Nat.card_Icc]
    have hR : (Hset.card : ℝ) ≤ ((H' + H' : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hR; linarith
  have hterm : ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ∀ h₁ ∈ Hset, ∀ h₂ ∈ Hset,
      ‖if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
      else 0‖ ≤
      if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * (M : ℝ) / (N : ℝ) ^ 2 else 0 := by
    intro n₁ hn₁ n₂ hn₂ h₁ _ h₂ _
    split_ifs with heq
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hn₁gt : (N : ℝ) < (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
      have hn₂gt : (N : ℝ) < (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).1
      have hb_le : |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| ≤ 1 / (N : ℝ) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos (lt_trans hNpos hn₁gt) (lt_trans hNpos hn₂gt))]
        have hbb : |b n₁| * |b n₂| ≤ 1 := by
          have := mul_le_mul (hb n₁) (hb n₂) (abs_nonneg _) zero_le_one; linarith
        calc |b n₁| * |b n₂| / ((n₁ : ℝ) * (n₂ : ℝ))
            ≤ 1 / ((n₁ : ℝ) * (n₂ : ℝ)) := by gcongr
          _ ≤ 1 / ((N : ℝ) * (N : ℝ)) := by gcongr
          _ = 1 / (N : ℝ) ^ 2 := by ring
      calc |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| * ‖phiSumBR r_φ (M : ℝ) 0‖
          ≤ (1 / (N : ℝ) ^ 2) * (3 * (M : ℝ)) :=
            mul_le_mul hb_le (norm_phiSumBR_zero_le hr) (norm_nonneg _) (by positivity)
        _ = 3 * (M : ℝ) / (N : ℝ) ^ 2 := by ring
    · simp
  have hfiber : ∀ h₁ ∈ Hset, ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ h₂ ∈ Hset,
        (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then (1 : ℝ) else 0) ≤
      Cτ * (2 * (H' : ℝ) * (N : ℝ)) ^ η := by
    intro h₁ hh₁ n₂ hn₂
    have hh₁ne : h₁ ≠ 0 := (Finset.mem_filter.mp hh₁).2
    have hh₁le : h₁.natAbs ≤ H' := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
    have hn₂gt : N < n₂ := (Finset.mem_Ioc.mp hn₂).1
    have hn₂le : n₂ ≤ 2 * N := (Finset.mem_Ioc.mp hn₂).2
    let u : ℕ := h₁.natAbs * n₂
    have hu_pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Int.natAbs_ne_zero.mpr hh₁ne) (by omega))
    have hu_le : (u : ℝ) ≤ 2 * (H' : ℝ) * (N : ℝ) := by
      have : u ≤ H' * (2 * N) := Nat.mul_le_mul hh₁le hn₂le
      have hR : (u : ℝ) ≤ ((H' * (2 * N) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    let P := (Finset.Ioc N (2 * N) ×ˢ Hset).filter (fun p => h₁ * (n₂ : ℤ) = p.2 * (p.1 : ℤ))
    have hsumP : ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ h₂ ∈ Hset,
        (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then (1 : ℝ) else 0) = (P.card : ℝ) := by
      have hnat : P.card = ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ h₂ ∈ Hset,
          if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 1 else 0 := by
        simp only [P, Finset.card_filter, Finset.sum_product]
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n₁ _ => by rw [Nat.cast_sum]; simp
    have hinj : P.card ≤ u.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
      · intro ⟨n₁, h₂⟩ hp
        obtain ⟨hpmem, heq⟩ := Finset.mem_filter.mp hp
        have hnat_eq : u = h₂.natAbs * n₁ := by
          have h1 := congrArg Int.natAbs heq
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
          exact h1
        exact Nat.mem_divisors.mpr ⟨⟨h₂.natAbs, by linarith⟩, by omega⟩
      · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
        simp only at hab; subst hab
        obtain ⟨hamem, haeq⟩ := Finset.mem_filter.mp ha
        obtain ⟨_, hbeq⟩ := Finset.mem_filter.mp hb
        have ha1pos : (0 : ℤ) < (a₁ : ℤ) := by
          have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hamem).1).1; omega
        have h2 : a₂ * (a₁ : ℤ) = b₂ * (a₁ : ℤ) := by linarith
        have h2' : a₂ = b₂ := mul_right_cancel₀ ha1pos.ne' h2
        subst h2'; rfl
    rw [hsumP]
    calc (P.card : ℝ) ≤ (u.divisors.card : ℝ) := by exact_mod_cast hinj
      _ ≤ Cτ * (u : ℝ) ^ η := hCτ u hu_pos
      _ ≤ Cτ * (2 * (H' : ℝ) * (N : ℝ)) ^ η := by gcongr
  calc ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
          else 0‖
      ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          ‖if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
          else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
    _ ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * (M : ℝ) / (N : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ =>
            hterm n₁ hn₁ n₂ hn₂ h₁ hh₁ h₂ hh₂
    _ = (3 * (M : ℝ) / (N : ℝ) ^ 2) *
        ∑ h₁ ∈ Hset, ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ h₂ ∈ Hset,
            (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then (1 : ℝ) else 0) := by
        have hite : ∀ n₁ n₂ : ℕ, ∀ h₁ h₂ : ℤ,
            (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * (M : ℝ) / (N : ℝ) ^ 2 else 0) =
            (3 * (M : ℝ) / (N : ℝ) ^ 2) *
              (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then (1 : ℝ) else 0) := by
          intro n₁ n₂ h₁ h₂; split_ifs <;> ring
        simp_rw [hite, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext n₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ (3 * (M : ℝ) / (N : ℝ) ^ 2) *
        ∑ _h₁ ∈ Hset, ∑ _n₂ ∈ Finset.Ioc N (2 * N), (Cτ * (2 * (H' : ℝ) * (N : ℝ)) ^ η) := by
        gcongr with h₁ hh₁ n₂ hn₂
        exact hfiber h₁ hh₁ n₂ hn₂
    _ = (3 * (M : ℝ) / (N : ℝ) ^ 2) * ((Hset.card : ℝ) * (N : ℝ) * (Cτ * (2 * (H' : ℝ) * (N : ℝ)) ^ η)) := by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have : 2 * N - N = N := by omega
        rw [this]; ring
    _ ≤ (3 * (M : ℝ) / (N : ℝ) ^ 2) * ((2 * (H' : ℝ)) * (N : ℝ) * (Cτ * (2 * (H' : ℝ) * (N : ℝ)) ^ η)) := by
        gcongr
    _ = (6 * Cτ) * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ η := by
        field_simp [hNpos.ne']; ring

lemma T_pos_triv_bound {C_t : ℝ} (hCt : 0 < C_t)
    (hL3 : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((5 : ℝ) / 4) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 4)) M t‖ ≤ C_t * (Real.sqrt (T / M) + 1 / M))
    {M N H' : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    {ξ : ℝ} (hξ : 0 < ξ)
    (hTmin : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      8 * C_t * (H' : ℝ) ^ 2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) := by
  intro Hset
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHset_card : (Hset.card : ℝ) ≤ 2 * (H' : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc 1 H').image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 H').image (fun k : ℕ => -(k : ℤ)) := by
      intro z hz
      obtain ⟨hzI, hz0⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzI
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · right; exact ⟨(-z).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · left; exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hc : Hset.card ≤ H' + H' := by
      calc Hset.card
          ≤ ((Finset.Icc 1 H').image (fun k : ℕ => (k : ℤ))).card +
            ((Finset.Icc 1 H').image (fun k : ℕ => -(k : ℤ))).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ (Finset.Icc 1 H').card + (Finset.Icc 1 H').card :=
            (add_le_add Finset.card_image_le Finset.card_image_le)
        _ = H' + H' := by simp [Nat.card_Icc]
    have hR : (Hset.card : ℝ) ≤ ((H' + H' : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hR; linarith
  have hterm : ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ∀ h₁ ∈ Hset, ∀ h₂ ∈ Hset,
      ‖if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
          phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
      else 0‖ ≤
      (2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) := by
    intro n₁ hn₁ n₂ hn₂ h₁ hh₁ h₂ hh₂
    split_ifs with hlt
    · have hn₁gt : (N : ℝ) < (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
      have hn₁le : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).2
      have hn₂gt : (N : ℝ) < (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).1
      have hn₂le : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).2
      have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := lt_trans hNpos hn₁gt
      have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := lt_trans hNpos hn₂gt
      let k : ℤ := h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have hk_le : (k : ℝ) ≤ 4 * (H' : ℝ) * (N : ℝ) := by
        have h1 : |h₁| ≤ (H' : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1)
        have h2 : |h₂| ≤ (H' : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1)
        have h1R : |(h₁ : ℝ)| ≤ (H' : ℝ) := by exact_mod_cast h1
        have h2R : |(h₂ : ℝ)| ≤ (H' : ℝ) := by exact_mod_cast h2
        have hkR : (k : ℝ) = (h₁ : ℝ) * (n₂ : ℝ) - (h₂ : ℝ) * (n₁ : ℝ) := by dsimp [k]; push_cast; ring
        rw [hkR]
        nlinarith [le_abs_self (h₁ : ℝ), neg_abs_le (h₂ : ℝ)]
      set t : ℝ := ((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ
      have ht_eq : t = (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) := by
        have hkR : (k : ℝ) = (h₁ : ℝ) * (n₂ : ℝ) - (h₂ : ℝ) * (n₁ : ℝ) := by dsimp [k]; push_cast; ring
        dsimp [t]; rw [hkR]; field_simp [hn₁pos.ne', hn₂pos.ne']
      have ht_pos : 0 < t := by rw [ht_eq]; positivity
      let T : ℝ := (2 / 3) * t
      have hT_ge : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ T := by
        refine hTmin.trans ?_
        dsimp [T]; rw [ht_eq]
        have hden : (n₁ : ℝ) * (n₂ : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
        have hq : ξ / (4 * (N : ℝ) ^ 2) ≤ (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) := by
          calc ξ / (4 * (N : ℝ) ^ 2) ≤ 1 * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) := by
                rw [one_mul]; exact div_le_div_of_nonneg_left hξ.le (by positivity) hden
            _ ≤ (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) := by gcongr
        linarith
      have hphi := hL3 (M : ℝ) T t hM2 hT_ge (by dsimp [T]; linarith) (by dsimp [T]; linarith)
      have hTM1 : 1 ≤ T / (M : ℝ) := by
        rw [one_le_div hMpos]
        have hMle : (M : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 4) := by
          conv_lhs => rw [← Real.rpow_one (M : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact hMle.trans hT_ge
      have h1M_le : 1 / (M : ℝ) ≤ Real.sqrt (T / (M : ℝ)) := by
        have h1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hMpos]; linarith
        have h2 : 1 ≤ Real.sqrt (T / (M : ℝ)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hTM1
        linarith
      have hT_ub : T / (M : ℝ) ≤ 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) := by
        have ht_ub : t / (M : ℝ) ≤ 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) := by
          rw [ht_eq]
          calc (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) / (M : ℝ)
              = (k : ℝ) * ξ / ((M : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) := by ring
            _ ≤ (4 * (H' : ℝ) * (N : ℝ)) * ξ / ((M : ℝ) * (N : ℝ) * (N : ℝ)) := by gcongr
            _ = 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) := by field_simp [hNpos.ne', hMpos.ne']
        calc T / (M : ℝ) = (2 / 3) * (t / (M : ℝ)) := by dsimp [T]; ring
          _ ≤ t / (M : ℝ) := by linarith [div_nonneg ht_pos.le hMpos.le]
          _ ≤ 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) := ht_ub
      have hb_le : |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| ≤ 1 / (N : ℝ) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hn₁pos hn₂pos)]
        have hbb : |b n₁| * |b n₂| ≤ 1 := by
          have := mul_le_mul (hb n₁) (hb n₂) (abs_nonneg _) zero_le_one; linarith
        calc |b n₁| * |b n₂| / ((n₁ : ℝ) * (n₂ : ℝ)) ≤ 1 / ((n₁ : ℝ) * (n₂ : ℝ)) := by gcongr
          _ ≤ 1 / ((N : ℝ) * (N : ℝ)) := by gcongr
          _ = 1 / (N : ℝ) ^ 2 := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| * ‖phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) t‖
          ≤ (1 / (N : ℝ) ^ 2) * (C_t * (2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))))) := by
            refine mul_le_mul hb_le ?_ (norm_nonneg _) (by positivity)
            calc ‖phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) t‖
                ≤ C_t * (Real.sqrt (T / (M : ℝ)) + 1 / (M : ℝ)) := hphi
              _ ≤ C_t * (2 * Real.sqrt (T / (M : ℝ))) := by gcongr; linarith
              _ ≤ C_t * (2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by gcongr
        _ = (2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) := by ring
    · simp; positivity
  calc _ ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          ‖if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
              phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
          else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
    _ ≤ ∑ _n₁ ∈ Finset.Ioc N (2 * N), ∑ _n₂ ∈ Finset.Ioc N (2 * N),
        ∑ _h₁ ∈ Hset, ∑ _h₂ ∈ Hset,
          ((2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ =>
            hterm n₁ hn₁ n₂ hn₂ h₁ hh₁ h₂ hh₂
    _ = ((N : ℝ) ^ 2 * (Hset.card : ℝ) ^ 2) *
        ((2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by
        simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have : 2 * N - N = N := by omega
        rw [this]; ring
    _ ≤ ((N : ℝ) ^ 2 * (2 * (H' : ℝ)) ^ 2) *
        ((2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by gcongr
    _ = 8 * C_t * (H' : ℝ) ^ 2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) := by
        field_simp [hNpos.ne']; ring

lemma T_pos_circle_method_le {M N H' r_φ : ℕ} (hN : 1 ≤ N) (_hH' : 1 ≤ H')
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (ξ : ℝ) {B_U : ℝ} (_hBU : 0 ≤ B_U)
    (hU : ∀ (α : ℝ), ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ‖∑ k ∈ Finset.Icc 1 (4 * H' * N),
        eC (-α * (k : ℝ)) * phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤ B_U) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (B_U / (N : ℝ) ^ 2) *
        ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ := by
  intro Hset
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcont_dir : ∀ (c : ℝ), Continuous (fun α : ℝ => dirichletSum H' (c * α)) := by
    intro c
    unfold dirichletSum
    have hc : ∀ s : Finset ℤ, Continuous (fun α : ℝ => ∑ h ∈ s, eC ((c * α) * (h : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (continuous_eC.comp ((continuous_const.mul continuous_id).mul continuous_const)).add ih
    exact hc _
  have hpair : ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ‖∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (B_U / (N : ℝ) ^ 2) *
        ∫ α in (0 : ℝ)..1,
          ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ := by
    intro n₁ hn₁ n₂ hn₂
    have hn₁gt : N < n₁ := (Finset.mem_Ioc.mp hn₁).1
    have hn₁le : n₁ ≤ 2 * N := (Finset.mem_Ioc.mp hn₁).2
    have hn₂gt : N < n₂ := (Finset.mem_Ioc.mp hn₂).1
    have hn₂le : n₂ ≤ 2 * N := (Finset.mem_Ioc.mp hn₂).2
    have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
    have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (show 0 < n₂ by omega)
    let Ufun : ℝ → ℂ := fun α => ∑ k ∈ Finset.Icc 1 (4 * H' * N),
      eC (-α * (k : ℝ)) * phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))
    have hinner_eq : (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0) =
        ∫ α in (0 : ℝ)..1,
          dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * Ufun α := by
      have h1 : (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
            phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
          else 0) =
          ∑ k ∈ Finset.Icc 1 (4 * H' * N),
            (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
              if h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = (k : ℤ) then (1 : ℂ) else 0) *
            phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ))) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.Icc 1 (4 * H' * N))]
        refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
        rw [Finset.sum_comm (s := Finset.Icc 1 (4 * H' * N))]
        refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
        have h1abs : |h₁| ≤ (H' : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1)
        have h2abs : |h₂| ≤ (H' : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1)
        split_ifs with hlt
        · let k₀ : ℕ := (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).toNat
          have hk₀eq : (k₀ : ℤ) = h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) := Int.toNat_of_nonneg (by omega)
          have hk₀mem : k₀ ∈ Finset.Icc 1 (4 * H' * N) := by
            have hbound : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≤ ((4 * H' * N : ℕ) : ℤ) := by
              have h1u : h₁ ≤ (H' : ℤ) := (abs_le.mp h1abs).2
              have h2l : -(H' : ℤ) ≤ h₂ := (abs_le.mp h2abs).1
              have hn1z : (n₁ : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast hn₁le
              have hn2z : (n₂ : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast hn₂le
              have hcast : ((4 * H' * N : ℕ) : ℤ) = 4 * (H' : ℤ) * (N : ℤ) := by push_cast; ring
              rw [hcast]; nlinarith
            have hk₀_le : k₀ ≤ 4 * H' * N := by exact_mod_cast (hk₀eq.le.trans hbound)
            exact Finset.mem_Icc.mpr ⟨by omega, hk₀_le⟩
          rw [Finset.sum_eq_single k₀]
          · simp only [hk₀eq.symm, ↓reduceIte, one_mul]
            congr 1
            have hk₀R : (k₀ : ℝ) = (h₁ : ℝ) * (n₂ : ℝ) - (h₂ : ℝ) * (n₁ : ℝ) := by
              have : ((k₀ : ℤ) : ℝ) = ((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) : ℤ) : ℝ) := by rw [hk₀eq]
              simpa using this
            rw [hk₀R]; field_simp [hn₁pos.ne', hn₂pos.ne']
          · intro k _ hk_ne
            have hne : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≠ (k : ℤ) := by omega
            simp [hne]
          · intro hnot; exact absurd hk₀mem hnot
        · symm
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hne : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) ≠ (k : ℤ) := by omega
          simp [hne]
      have h2 : ∀ k ∈ Finset.Icc 1 (4 * H' * N),
          (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
            if h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = (k : ℤ) then (1 : ℂ) else 0) =
          ∫ α in (0 : ℝ)..1,
            dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * eC (-α * (k : ℝ)) := by
        intro k _
        have hexp : ∀ α : ℝ,
            dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * eC (-α * (k : ℝ)) =
            ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
              eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by
          intro α
          unfold dirichletSum
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          rw [← eC_add, ← eC_add]
          congr 1; push_cast; ring
        simp_rw [hexp]
        have hint_e : ∀ h₁ h₂ : ℤ, IntervalIntegrable (fun α : ℝ =>
            eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ)))) volume 0 1 := fun h₁ h₂ =>
          (continuous_eC.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
        have hint_h1 : ∀ h₁ : ℤ, IntervalIntegrable (fun α : ℝ => ∑ h₂ ∈ Hset,
            eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ)))) volume 0 1 := fun h₁ => by
          have : (fun α : ℝ => ∑ h₂ ∈ Hset,
              eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ)))) =
              ∑ h₂ ∈ Hset, fun α : ℝ =>
                eC (α * (((h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by ext α; simp
          rw [this]; exact IntervalIntegrable.sum Hset fun h₂ _ => hint_e h₁ h₂
        rw [intervalIntegral.integral_finsetSum fun h₁ _ => hint_h1 h₁]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [intervalIntegral.integral_finsetSum fun h₂ _ => hint_e h₁ h₂]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [integral_eC_int]
        split_ifs with hz hsub <;> first | rfl | omega
      rw [h1]
      have h3 : (∑ k ∈ Finset.Icc 1 (4 * H' * N),
          (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
            if h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = (k : ℤ) then (1 : ℂ) else 0) *
          phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))) =
          ∑ k ∈ Finset.Icc 1 (4 * H' * N),
            ∫ α in (0 : ℝ)..1,
              dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) *
                (eC (-α * (k : ℝ)) * phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [h2 k hk, ← intervalIntegral.integral_mul_const]
        congr 1; ext α; ring
      rw [h3]
      have hint_k : ∀ k ∈ Finset.Icc 1 (4 * H' * N), IntervalIntegrable (fun α : ℝ =>
          dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) *
            (eC (-α * (k : ℝ)) * phiSumBR r_φ (M : ℝ) ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ))))) volume 0 1 := by
        intro k _
        have hc1 : Continuous (fun α : ℝ => dirichletSum H' (α * (n₂ : ℝ))) := by
          simpa [mul_comm] using hcont_dir (n₂ : ℝ)
        have hc2 : Continuous (fun α : ℝ => dirichletSum H' (-α * (n₁ : ℝ))) := by
          have : (fun α : ℝ => dirichletSum H' (-α * (n₁ : ℝ))) =
              fun α => dirichletSum H' ((-(n₁ : ℝ)) * α) := by ext α; congr 1; ring
          rw [this]; exact hcont_dir (-(n₁ : ℝ))
        exact ((hc1.mul hc2).mul
          ((continuous_eC.comp (continuous_id.neg.mul continuous_const)).mul continuous_const)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_finsetSum hint_k]
      congr 1; ext α; dsimp [Ufun]; rw [Finset.mul_sum]
    have hfactor : (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0) =
        ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
          (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
            if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
              phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
            else 0) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      split_ifs <;> ring
    rw [hfactor, hinner_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb_le : |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| ≤ 1 / (N : ℝ) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hn₁pos hn₂pos)]
      have hbb : |b n₁| * |b n₂| ≤ 1 := by
        have := mul_le_mul (hb n₁) (hb n₂) (abs_nonneg _) zero_le_one; linarith
      calc |b n₁| * |b n₂| / ((n₁ : ℝ) * (n₂ : ℝ)) ≤ 1 / ((n₁ : ℝ) * (n₂ : ℝ)) := by gcongr
        _ ≤ 1 / ((N : ℝ) * (N : ℝ)) := by gcongr
        _ = 1 / (N : ℝ) ^ 2 := by ring
    have hint_norm : ‖∫ α in (0 : ℝ)..1,
        dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * Ufun α‖ ≤
        B_U * ∫ α in (0 : ℝ)..1,
          ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ := by
      have hc1 : Continuous (fun α : ℝ => dirichletSum H' (α * (n₂ : ℝ))) := by
        simpa [mul_comm] using hcont_dir (n₂ : ℝ)
      have hc2 : Continuous (fun α : ℝ => dirichletSum H' (-α * (n₁ : ℝ))) := by
        have : (fun α : ℝ => dirichletSum H' (-α * (n₁ : ℝ))) =
            fun α => dirichletSum H' ((-(n₁ : ℝ)) * α) := by ext α; congr 1; ring
        rw [this]; exact hcont_dir (-(n₁ : ℝ))
      have hint_rhs : IntervalIntegrable (fun α : ℝ =>
          B_U * ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) volume 0 1 :=
        ((hc1.mul hc2).norm.const_mul B_U).intervalIntegrable 0 1
      have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (f := fun α : ℝ => dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * Ufun α)
        (g := fun α : ℝ => B_U * ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖)
        (Filter.Eventually.of_forall fun α _ => ?_) hint_rhs
      · rw [intervalIntegral.integral_const_mul] at hle; exact hle
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hU α n₁ hn₁ n₂ hn₂) (norm_nonneg _)
    calc |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| *
          ‖∫ α in (0 : ℝ)..1,
            dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ)) * Ufun α‖
        ≤ (1 / (N : ℝ) ^ 2) *
          (B_U * ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) :=
          mul_le_mul hb_le hint_norm (norm_nonneg _) (by positivity)
      _ = (B_U / (N : ℝ) ^ 2) *
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ := by ring
  calc _ ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ‖∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
              phiSumBR r_φ (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
          else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        (B_U / (N : ℝ) ^ 2) *
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hpair n₁ hn₁ n₂ hn₂
    _ = (B_U / (N : ℝ) ^ 2) *
        ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖ := by
        simp_rw [← Finset.mul_sum]

/-! ### 4. Dyadic block estimate for `U(α, q, K, K₁)` via Lemma 3 + Abel + VdC4 -/

lemma dyadic_U_block_bound
    (hL3p : Lemma3PoissonProp) (hV4 : Vdc4SqrtProp) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q K K₁ : ℕ) (ξ α : ℝ),
        2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
        0 < ξ → (M : ℝ) ^ ((5 : ℝ) / 4) ≤ (K : ℝ) * ξ / (q : ℝ) →
        ‖∑ k ∈ Finset.Ioc K K₁,
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
        C * ((ξ / ((q : ℝ) * (M : ℝ))) ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) +
             (K : ℝ) ^ ((3 : ℝ) / 2) + (K : ℝ) / (M : ℝ)) := by
  obtain ⟨Cp, hCppos, hLp⟩ := hL3p (1 / 4) (by norm_num)
  obtain ⟨Cv, hCvpos, hV⟩ := hV4
  let C : ℝ := max Cp (10 * Cp * Cv * max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2)))
  refine ⟨C, by positivity, fun M q K K₁ ξ α hM hq hK hKK₁ hK₁2 hξ hTge => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let T : ℝ := (K : ℝ) * ξ / (q : ℝ)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTge' : (M : ℝ) ^ (1 + (1 : ℝ) / 4) ≤ T := by
    have : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    rw [this]; exact hTge
  obtain ⟨b, hb_bound, hb_lip, hb_approx⟩ := hLp (M : ℝ) T hM2 hTge'
  let Lset := Finset.Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊
  let approx (k : ℕ) : ℂ :=
    ((Real.sqrt ((M : ℝ) ^ 3 / T) : ℝ) : ℂ) *
      ∑ ℓ ∈ Lset, b ((k : ℝ) * ξ / (q : ℝ)) ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ))))
  have hmem_Ioc : ∀ k ∈ Finset.Ioc K K₁, (k : ℝ) * ξ / (q : ℝ) ∈ Set.Ioc T (2 * T) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    have hk1 : (K : ℝ) < (k : ℝ) := by exact_mod_cast h1
    have hk2 : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (h2.trans hK₁2)
    refine ⟨by dsimp [T]; gcongr, ?_⟩
    dsimp [T]; calc (k : ℝ) * ξ / (q : ℝ) ≤ (2 * (K : ℝ)) * ξ / (q : ℝ) := by gcongr
      _ = 2 * ((K : ℝ) * ξ / (q : ℝ)) := by ring
  have hsplit_err : ‖∑ k ∈ Finset.Ioc K K₁,
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      ‖∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k‖ + Cp * ((K : ℝ) / (M : ℝ)) := by
    have hdiff : (∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))) -
        (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k) =
        ∑ k ∈ Finset.Ioc K K₁,
          eC (-α * (k : ℝ)) *
            (phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have herr : ‖∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) *
          (phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k)‖ ≤
        Cp * ((K : ℝ) / (M : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc K K₁,
            ‖eC (-α * (k : ℝ)) *
              (phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ioc K K₁, (Cp / (M : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, norm_eC, one_mul]
            exact hb_approx _ (hmem_Ioc k hk)
        _ = ((K₁ - K : ℕ) : ℝ) * (Cp / (M : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (Cp / (M : ℝ)) := by
            gcongr; exact_mod_cast (show K₁ - K ≤ K by omega)
        _ = Cp * ((K : ℝ) / (M : ℝ)) := by ring
    have htri := norm_le_norm_add_norm_sub'
      (∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 4)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)))
      (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k)
    rw [hdiff] at htri
    linarith
  let R : ℝ := ξ / ((q : ℝ) * (M : ℝ))
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hmain_swap : (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k) =
      ((Real.sqrt ((M : ℝ) ^ 3 / T) : ℝ) : ℂ) *
        ∑ ℓ ∈ Lset, ∑ k ∈ Finset.Ioc K K₁,
          b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
            eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ)) := by
    dsimp [approx]
    simp_rw [← mul_assoc, mul_comm (eC _), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun k _ => ?_
    have harg : 2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ))) + (-α * (k : ℝ)) =
        2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ) := by
      have : (ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)) = ((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ) := by ring
      rw [this]; ring
    calc eC (-α * (k : ℝ)) *
          (b ((k : ℝ) * ξ / (q : ℝ)) ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)))))
        = b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          (eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)))) * eC (-α * (k : ℝ))) := by ring
      _ = b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ)) := by
          rw [← eC_add, harg]
  have hinner_ell : ∀ ℓ ∈ Lset,
      ‖∑ k ∈ Finset.Ioc K K₁,
        b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖ ≤
      (2 * Cp * Cv * max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2))) *
        (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2)) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Ioc.mp hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hℓ_lb : T / (5 * (M : ℝ) ^ 2) < (ℓ : ℝ) := by
      have h1 : T / (5 * (M : ℝ) ^ 2) < (⌊T / (5 * (M : ℝ) ^ 2)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (⌊T / (5 * (M : ℝ) ^ 2)⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by
        exact_mod_cast (show ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ + 1 ≤ ℓ by omega)
      linarith
    have hℓ_ub : (ℓ : ℝ) ≤ 5 * T / (M : ℝ) ^ 2 :=
      (Nat.cast_le.mpr hℓ2).trans (Nat.floor_le (by positivity))
    let c : ℝ := (ℓ : ℝ) * ξ / (q : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let F : ℝ := Real.sqrt c / Real.sqrt (K : ℝ)
    have hF_sq : F ^ 2 = c / (K : ℝ) := by
      dsimp [F]; rw [div_pow, Real.sq_sqrt hc_pos.le, Real.sq_sqrt hKpos.le]
    have hF_pos : 0 < F := by dsimp [F]; positivity
    have hF_ub : F ≤ Real.sqrt 5 * R := by
      have hsq : F ^ 2 ≤ (Real.sqrt 5 * R) ^ 2 := by
        rw [hF_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        dsimp [c, R, T] at hℓ_ub ⊢
        calc (ℓ : ℝ) * ξ / (q : ℝ) / (K : ℝ)
            ≤ (5 * ((K : ℝ) * ξ / (q : ℝ)) / (M : ℝ) ^ 2) * ξ / (q : ℝ) / (K : ℝ) := by gcongr
          _ = 5 * (ξ / ((q : ℝ) * (M : ℝ))) ^ 2 := by field_simp [hqpos.ne', hKpos.ne', hMpos.ne']
      nlinarith [sq_nonneg (F - Real.sqrt 5 * R),
        show (0 : ℝ) ≤ Real.sqrt 5 * R by positivity]
    have hF_lb : R / Real.sqrt 5 ≤ F := by
      have hsq : (R / Real.sqrt 5) ^ 2 ≤ F ^ 2 := by
        rw [hF_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        dsimp [c, R, T] at hℓ_lb ⊢
        calc (ξ / ((q : ℝ) * (M : ℝ))) ^ 2 / 5
            = ((K : ℝ) * ξ / (q : ℝ) / (5 * (M : ℝ) ^ 2)) * ξ / (q : ℝ) / (K : ℝ) := by
              field_simp [hqpos.ne', hKpos.ne', hMpos.ne']
          _ ≤ (ℓ : ℝ) * ξ / (q : ℝ) / (K : ℝ) := by gcongr
      nlinarith [show (0 : ℝ) ≤ R / Real.sqrt 5 by positivity]
    let B_g : ℝ := Cv * (F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) +
      (K : ℝ) * F ^ (-(1 : ℝ) / 2))
    have habel := abel_summation_Ioc hKK₁
      (f := fun k => b ((k : ℝ) * ξ / (q : ℝ)) ℓ)
      (g := fun k => eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ)))
      (M_f := Cp) (D_f := Cp / (K : ℝ)) (B_g := B_g)
      hCppos.le (by positivity) (by dsimp [B_g]; positivity)
      (hb_bound _ (hmem_Ioc K₁ (Finset.mem_Ioc.mpr ⟨hKK₁, le_rfl⟩)) ℓ hℓ)
      (fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        have ht1 := hmem_Ioc k (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have ht2 := hmem_Ioc (k + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hle12 : (k : ℝ) * ξ / (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ξ / (q : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ k
        have hlip := hb_lip ℓ hℓ _ _ ht1.1 hle12 ht2.2
        refine hlip.trans_eq ?_
        dsimp [T]; push_cast; field_simp [hqpos.ne', hKpos.ne', hξ.ne']; ring)
      (fun j hj => by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
        exact hV c α K j hc_pos hK hj1 (hj2.trans hK₁2))
    have hpref : Cp + ((K₁ - K : ℕ) : ℝ) * (Cp / (K : ℝ)) ≤ 2 * Cp := by
      have hKdiff : ((K₁ - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show K₁ - K ≤ K by omega)
      calc Cp + ((K₁ - K : ℕ) : ℝ) * (Cp / (K : ℝ))
          ≤ Cp + (K : ℝ) * (Cp / (K : ℝ)) := by gcongr
        _ = 2 * Cp := by field_simp [hKpos.ne']; ring
    have hF1 : F ^ ((1 : ℝ) / 14) ≤ (Real.sqrt 5) ^ ((1 : ℝ) / 14) * R ^ ((1 : ℝ) / 14) := by
      calc F ^ ((1 : ℝ) / 14) ≤ (Real.sqrt 5 * R) ^ ((1 : ℝ) / 14) :=
            Real.rpow_le_rpow hF_pos.le hF_ub (by norm_num)
        _ = (Real.sqrt 5) ^ ((1 : ℝ) / 14) * R ^ ((1 : ℝ) / 14) :=
            Real.mul_rpow (Real.sqrt_nonneg 5) hRpos.le
    have hF2 : F ^ (-(1 : ℝ) / 2) ≤ (Real.sqrt 5) ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ) / 2) := by
      have hneg : -(1 : ℝ) / 2 ≤ 0 := by norm_num
      calc F ^ (-(1 : ℝ) / 2) ≤ (R / Real.sqrt 5) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hF_lb hneg
        _ = R ^ (-(1 : ℝ) / 2) / (Real.sqrt 5) ^ (-(1 : ℝ) / 2) :=
            Real.div_rpow hRpos.le (Real.sqrt_nonneg 5) _
        _ = (Real.sqrt 5) ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ) / 2) := by
            have hneg_eq : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
            rw [hneg_eq, Real.rpow_neg (Real.sqrt_nonneg 5), div_inv_eq_mul, mul_comm]
    let M5 := max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2))
    have hBg_le : B_g ≤ Cv * M5 *
        (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2)) := by
      dsimp [B_g]
      have h1 : F ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) ≤
          M5 * (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14)) := by
        calc _ ≤ ((Real.sqrt 5) ^ ((1 : ℝ) / 14) * R ^ ((1 : ℝ) / 14)) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
              gcongr
          _ ≤ M5 * R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) := by
              gcongr; exact le_max_left _ _
          _ = M5 * (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14)) := by ring
      have h2 : (K : ℝ) * F ^ (-(1 : ℝ) / 2) ≤ M5 * ((K : ℝ) * R ^ (-(1 : ℝ) / 2)) := by
        calc _ ≤ (K : ℝ) * ((Real.sqrt 5) ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ) / 2)) := by gcongr
          _ ≤ (K : ℝ) * (M5 * R ^ (-(1 : ℝ) / 2)) := by gcongr; exact le_max_right _ _
          _ = M5 * ((K : ℝ) * R ^ (-(1 : ℝ) / 2)) := by ring
      nlinarith [hCvpos]
    calc _ ≤ (Cp + ((K₁ - K : ℕ) : ℝ) * (Cp / (K : ℝ))) * B_g := habel
      _ ≤ (2 * Cp) * (Cv * M5 *
          (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul hpref hBg_le (by dsimp [B_g]; positivity) (by positivity)
      _ = (2 * Cp * Cv * M5) *
          (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2)) := by ring
  have hLcard : (Lset.card : ℝ) ≤ 5 * T / (M : ℝ) ^ 2 := by
    have h1 : Lset.card ≤ ⌊5 * T / (M : ℝ) ^ 2⌋₊ := by
      dsimp [Lset]; rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hsqrt_L : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) =
      5 * (R ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hKR : (K : ℝ) * R = T / (M : ℝ) := by dsimp [T, R]; field_simp [hqpos.ne', hMpos.ne']
    have hsq : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) = 5 * Real.sqrt ((K : ℝ) * R) := by
      rw [hKR]
      have h1 : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) =
          5 * Real.sqrt (((M : ℝ) ^ 3 / T) * (T / (M : ℝ) ^ 2) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
      rw [h1]
      congr 2; field_simp [hMpos.ne', hTpos.ne']
    rw [hsq, Real.sqrt_eq_rpow, Real.mul_rpow hKpos.le hRpos.le]; ring
  have hmain_bound : ‖∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k‖ ≤
      (10 * Cp * Cv * max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2))) *
        (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [hmain_swap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    let M5 := max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2))
    calc Real.sqrt ((M : ℝ) ^ 3 / T) *
          ‖∑ ℓ ∈ Lset, ∑ k ∈ Finset.Ioc K K₁,
            b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
              eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖
        ≤ Real.sqrt ((M : ℝ) ^ 3 / T) *
          ∑ ℓ ∈ Lset, ‖∑ k ∈ Finset.Ioc K K₁,
            b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
              eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ Real.sqrt ((M : ℝ) ^ 3 / T) *
          ∑ _ℓ ∈ Lset, ((2 * Cp * Cv * M5) *
            (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2))) := by
          gcongr with ℓ hℓ; exact hinner_ell ℓ hℓ
      _ = (Real.sqrt ((M : ℝ) ^ 3 / T) * (Lset.card : ℝ)) *
          ((2 * Cp * Cv * M5) *
            (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2)) *
          ((2 * Cp * Cv * M5) *
            (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2))) := by
          gcongr
      _ = (10 * Cp * Cv * M5) *
          (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [hsqrt_L]
          have hR1 : R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 14) = R ^ ((4 : ℝ) / 7) := by
            rw [← Real.rpow_add hRpos]; norm_num
          have hR2 : R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hRpos]; norm_num
          have hK1 : (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((11 : ℝ) / 14) = (K : ℝ) ^ ((9 : ℝ) / 7) := by
            rw [← Real.rpow_add hKpos]; norm_num
          have hK2 : (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) = (K : ℝ) ^ ((3 : ℝ) / 2) := by
            conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
            rw [← Real.rpow_add hKpos]; norm_num
          calc 5 * (R ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2)) *
                (2 * Cp * Cv * M5 *
                  (R ^ ((1 : ℝ) / 14) * (K : ℝ) ^ ((11 : ℝ) / 14) + (K : ℝ) * R ^ (-(1 : ℝ) / 2)))
              = (10 * Cp * Cv * M5) *
                ((R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 14)) *
                  ((K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((11 : ℝ) / 14)) +
                  ((K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ)) *
                  (R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ) / 2))) := by ring
            _ = (10 * Cp * Cv * M5) *
                (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2)) := by
                rw [hR1, hR2, hK1, hK2, mul_one]
  calc _ ≤ (10 * Cp * Cv * max ((Real.sqrt 5) ^ ((1 : ℝ) / 14)) ((Real.sqrt 5) ^ ((1 : ℝ) / 2))) *
          (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2)) +
        Cp * ((K : ℝ) / (M : ℝ)) := by linarith
    _ ≤ C * (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2)) +
        C * ((K : ℝ) / (M : ℝ)) := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = C * (R ^ ((4 : ℝ) / 7) * (K : ℝ) ^ ((9 : ℝ) / 7) + (K : ℝ) ^ ((3 : ℝ) / 2) + (K : ℝ) / (M : ℝ)) := by
        ring

end

end IwaniecLaborde
