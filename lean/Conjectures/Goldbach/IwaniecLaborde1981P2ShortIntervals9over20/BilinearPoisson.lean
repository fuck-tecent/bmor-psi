import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearSmoothPoisson

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace IwaniecLaborde

noncomputable section

/-! ### 3. Dirichlet sum, distance to nearest integer, and Lemma 5 -/

def dirichletSum (H : ℕ) (β : ℝ) : ℂ :=
  ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0), eC (β * (h : ℝ))

def distToInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

lemma distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

lemma distToInt_le_half (t : ℝ) : distToInt t ≤ 1 / 2 := abs_sub_round t

lemma distToInt_le_abs_sub (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := round_le t k

lemma distToInt_le_iff {t Δ : ℝ} : distToInt t ≤ Δ ↔ ∃ k : ℤ, |t - (k : ℝ)| ≤ Δ :=
  ⟨fun h => ⟨round t, h⟩, fun ⟨k, hk⟩ => (distToInt_le_abs_sub t k).trans hk⟩

lemma distToInt_neg (t : ℝ) : distToInt (-t) = distToInt t := by
  refine le_antisymm ?_ ?_
  · rw [distToInt_le_iff]
    refine ⟨-(round t), ?_⟩
    have : -t - ((-(round t) : ℤ) : ℝ) = -(t - (round t : ℝ)) := by push_cast; ring
    rw [this, abs_neg]; exact le_rfl
  · rw [distToInt_le_iff]
    refine ⟨-(round (-t)), ?_⟩
    have : t - ((-(round (-t)) : ℤ) : ℝ) = -(-t - (round (-t) : ℝ)) := by push_cast; ring
    rw [this, abs_neg]; exact le_rfl

lemma two_mul_distToInt_le_abs_sin (β : ℝ) :
    2 * distToInt β ≤ |Real.sin (Real.pi * β)| := by
  let u := distToInt β
  have hu0 : 0 ≤ u := distToInt_nonneg β
  have hu1 : u ≤ 1 / 2 := distToInt_le_half β
  have hpi_u : 0 ≤ Real.pi * u ∧ Real.pi * u ≤ Real.pi / 2 :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hsin_lb : 2 * u ≤ Real.sin (Real.pi * u) := by
    have h := Real.mul_le_sin hpi_u.1 hpi_u.2
    have hsimp : 2 / Real.pi * (Real.pi * u) = 2 * u := by
      field_simp [Real.pi_ne_zero]
    rwa [hsimp] at h
  have hsin_eq : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * u) := by
    have hshift : Real.pi * β = Real.pi * (β - (round β : ℝ)) + (round β : ℤ) * Real.pi := by ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have habs_sin : |Real.sin (Real.pi * (β - (round β : ℝ)))| =
        Real.sin (Real.pi * |β - (round β : ℝ)|) := by
      rcases le_or_gt 0 (β - (round β : ℝ)) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, abs_sub_round β, abs_of_nonneg h]))]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, ← abs_neg,
          abs_of_nonneg (by
            rw [← Real.sin_neg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, abs_sub_round β, abs_of_neg h]))]
    exact habs_sin
  rw [hsin_eq]
  exact hsin_lb

lemma dirichletSum_eq_two_sum_cos (H : ℕ) (β : ℝ) :
    dirichletSum H β = ∑ h ∈ Finset.Icc 1 H, ((2 * Real.cos (2 * Real.pi * β * (h : ℝ)) : ℝ) : ℂ) := by
  unfold dirichletSum
  have hpart : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (· ≠ 0) =
      ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ))) ∪
      ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hz0⟩
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · right; refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint
      ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz2
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    omega
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Int.cast_natCast, Int.cast_neg, mul_neg, eC]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((β * (h : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * β * (h : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(β * (h : ℝ)) : ℝ) : ℂ) =
      -(((2 * Real.pi * β * (h : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h3 : Complex.exp (-(((2 * Real.pi * β * (h : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Complex.cos ((2 * Real.pi * β * (h : ℝ) : ℝ) : ℂ) -
      Complex.sin ((2 * Real.pi * β * (h : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, Complex.exp_mul_I, h3]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  push_cast; ring

lemma norm_dirichletSum_le_two_mul (H : ℕ) (β : ℝ) :
    ‖dirichletSum H β‖ ≤ 2 * (H : ℝ) := by
  rw [dirichletSum_eq_two_sum_cos]
  calc ‖∑ h ∈ Finset.Icc 1 H, ((2 * Real.cos (2 * Real.pi * β * (h : ℝ)) : ℝ) : ℂ)‖
      ≤ ∑ h ∈ Finset.Icc 1 H, ‖((2 * Real.cos (2 * Real.pi * β * (h : ℝ)) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.Icc 1 H, (2 : ℝ) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        have := Real.abs_cos_le_one (2 * Real.pi * β * (h : ℝ))
        linarith
    _ = 2 * (H : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

lemma norm_dirichletSum_le_two_div_sin (H : ℕ) (β : ℝ) (hsin : Real.sin (Real.pi * β) ≠ 0) :
    ‖dirichletSum H β‖ ≤ 2 / |Real.sin (Real.pi * β)| := by
  rw [dirichletSum_eq_two_sum_cos, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have htele : (∑ h ∈ Finset.Icc 1 H, 2 * Real.cos (2 * Real.pi * β * (h : ℝ))) *
      Real.sin (Real.pi * β) =
      Real.sin ((2 * (H : ℝ) + 1) * Real.pi * β) - Real.sin (Real.pi * β) := by
    rw [Finset.sum_mul]
    have hterm : ∀ h : ℕ, 2 * Real.cos (2 * Real.pi * β * (h : ℝ)) * Real.sin (Real.pi * β) =
        Real.sin ((2 * (h : ℝ) + 1) * Real.pi * β) -
        Real.sin ((2 * (h : ℝ) - 1) * Real.pi * β) := by
      intro h
      have hs1 := Real.sin_add (2 * Real.pi * β * (h : ℝ)) (Real.pi * β)
      have hs2 := Real.sin_sub (2 * Real.pi * β * (h : ℝ)) (Real.pi * β)
      have ha1 : (2 * (h : ℝ) + 1) * Real.pi * β = 2 * Real.pi * β * (h : ℝ) + Real.pi * β := by ring
      have ha2 : (2 * (h : ℝ) - 1) * Real.pi * β = 2 * Real.pi * β * (h : ℝ) - Real.pi * β := by ring
      rw [ha1, ha2, hs1, hs2]; ring
    simp_rw [hterm]
    induction H with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast
      have hmid : (2 * ((k : ℝ) + 1) - 1) * Real.pi * β = (2 * (k : ℝ) + 1) * Real.pi * β := by ring
      rw [hmid]; ring
  have habs_pos : 0 < |Real.sin (Real.pi * β)| := abs_pos.mpr hsin
  rw [le_div_iff₀ habs_pos, ← abs_mul, htele]
  calc |Real.sin ((2 * (H : ℝ) + 1) * Real.pi * β) - Real.sin (Real.pi * β)|
      ≤ |Real.sin ((2 * (H : ℝ) + 1) * Real.pi * β)| + |Real.sin (Real.pi * β)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

lemma norm_dirichletSum_le_inv_max {H : ℕ} (hH : 1 ≤ H) (β : ℝ) :
    ‖dirichletSum H β‖ ≤ 2 / max ((H : ℝ)⁻¹) (distToInt β) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  rcases le_or_gt (distToInt β) ((H : ℝ)⁻¹) with hle | hgt
  · rw [max_eq_left hle, div_inv_eq_mul]
    exact norm_dirichletSum_le_two_mul H β
  · rw [max_eq_right hgt.le]
    have hdpos : 0 < distToInt β := lt_trans (inv_pos.mpr hHpos) hgt
    have hsin_lb := two_mul_distToInt_le_abs_sin β
    have hsin_ne : Real.sin (Real.pi * β) ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hsin_lb; linarith
    calc ‖dirichletSum H β‖
        ≤ 2 / |Real.sin (Real.pi * β)| := norm_dirichletSum_le_two_div_sin H β hsin_ne
      _ ≤ 2 / (2 * distToInt β) := by gcongr
      _ = 1 / distToInt β := by field_simp [hdpos.ne']
      _ ≤ 2 / distToInt β := by gcongr; norm_num

lemma real_log_le_rpow_div {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) :
    Real.log u ≤ u ^ δ / δ := by
  have hu_pos : 0 < u := by linarith
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos δ)
  rw [Real.log_rpow hu_pos] at h1
  rw [le_div_iff₀ hδ]
  linarith

lemma natLog_sq_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ((Nat.log 2 H : ℝ) + 1) ^ 2 ≤ C * ((H : ℝ) + 1) ^ ε := by
  let C : ℝ := (1 / ((ε / 2) * Real.log 2) + 1) ^ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun H hH => ?_⟩
  have hH1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h2pow : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) + 1 := by
    have h1 : 2 ^ (Nat.log 2 H) ≤ H := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ (Nat.log 2 H) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hlog_le : (Nat.log 2 H : ℝ) ≤ Real.log ((H : ℝ) + 1) / Real.log 2 := by
    have h := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hlog2).mpr h
  have hlin : (Nat.log 2 H : ℝ) + 1 ≤ (1 / ((ε / 2) * Real.log 2) + 1) * ((H : ℝ) + 1) ^ (ε / 2) := by
    have hr := real_log_le_rpow_div hH1 (half_pos hε)
    have hge1 : (1 : ℝ) ≤ ((H : ℝ) + 1) ^ (ε / 2) := Real.one_le_rpow hH1 (half_pos hε).le
    have hdiv : Real.log ((H : ℝ) + 1) / Real.log 2 ≤
        (1 / ((ε / 2) * Real.log 2)) * ((H : ℝ) + 1) ^ (ε / 2) := by
      have : (((H : ℝ) + 1) ^ (ε / 2) / (ε / 2)) / Real.log 2 =
          (1 / ((ε / 2) * Real.log 2)) * ((H : ℝ) + 1) ^ (ε / 2) := by
        field_simp [hε.ne', hlog2.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right hr hlog2.le
    calc (Nat.log 2 H : ℝ) + 1
        ≤ (1 / ((ε / 2) * Real.log 2)) * ((H : ℝ) + 1) ^ (ε / 2) + 1 := by linarith
      _ ≤ (1 / ((ε / 2) * Real.log 2)) * ((H : ℝ) + 1) ^ (ε / 2) +
          1 * ((H : ℝ) + 1) ^ (ε / 2) := by linarith
      _ = (1 / ((ε / 2) * Real.log 2) + 1) * ((H : ℝ) + 1) ^ (ε / 2) := by ring
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  rw [mul_pow, ← Real.rpow_natCast (((H : ℝ) + 1) ^ (ε / 2)) 2,
    ← Real.rpow_mul (by positivity)] at hsq
  have hexp : ε / 2 * ((2 : ℕ) : ℝ) = ε := by push_cast; ring
  rwa [hexp] at hsq

private lemma count_quadruples_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ₂ : ℝ), 1 ≤ N → 0 ≤ Δ₂ → Δ₂ ≤ 1 / 2 →
      (((Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
        Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun q =>
          |((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ) : ℝ)| ≤
            4 * Δ₂ * (N : ℝ))).card : ℝ) ≤
        C * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 2) (half_pos hε)
  let C : ℝ := 16 * (2 : ℝ) ^ ε * Cτ + 6
  refine ⟨C, by positivity, fun N Δ₂ hN hΔ0 hΔ1 => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let Q := (Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
    Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun q =>
      |((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ) : ℝ)| ≤
        4 * Δ₂ * (N : ℝ))
  let Q0 := Q.filter (fun q => q.2.2.1 = 0 ∨ q.2.2.2 = 0)
  let Qp := Q.filter (fun q => 1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2)
  have hQsub : Q ⊆ Q0 ∪ Qp := by
    intro q hq
    rw [Finset.mem_union]
    by_cases h0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hq, h0⟩)
    · push Not at h0
      exact Or.inr (Finset.mem_filter.mpr ⟨hq, ⟨Nat.one_le_iff_ne_zero.mpr h0.1,
        Nat.one_le_iff_ne_zero.mpr h0.2⟩⟩)
  have hQ0_card : (Q0.card : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by
    let S1 := Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
      ({0} : Finset ℕ) ×ˢ Finset.Icc 0 2
    let S2 := Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
      Finset.Icc 0 2 ×ˢ ({0} : Finset ℕ)
    have hsub0 : Q0 ⊆ S1 ∪ S2 := by
      intro ⟨n₁, n₂, k₁, k₂⟩ hq
      obtain ⟨hqQ, hk0⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqmem, hdiff⟩ := Finset.mem_filter.mp hqQ
      simp only [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc] at hqmem
      rcases hqmem with ⟨hn₁, hn₂, hk₁, hk₂⟩
      rw [Finset.mem_union]
      rcases hk0 with hk10 | hk20
      · left
        have hk10' : k₁ = 0 := hk10
        subst hk10'
        have hk₂_le : k₂ ≤ 2 := by
          simp only [Nat.cast_zero, Int.cast_zero, zero_mul, zero_sub, abs_neg] at hdiff
          have h1 : (k₂ : ℝ) * (n₁ : ℝ) ≤ 4 * Δ₂ * (N : ℝ) := by
            have := abs_of_nonneg (show (0 : ℝ) ≤ (k₂ : ℝ) * (n₁ : ℝ) by positivity)
            simpa [this] using hdiff
          have h2 : (N : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁.1
          have h3 : (k₂ : ℝ) * (N : ℝ) ≤ 2 * (N : ℝ) := by nlinarith
          have h4 : (k₂ : ℝ) ≤ 2 := by nlinarith
          exact_mod_cast h4
        simp only [S1, Finset.mem_product, Finset.mem_Ioc, Finset.mem_singleton, Finset.mem_Icc]
        exact ⟨hn₁, hn₂, trivial, ⟨Nat.zero_le _, hk₂_le⟩⟩
      · right
        have hk20' : k₂ = 0 := hk20
        subst hk20'
        have hk₁_le : k₁ ≤ 2 := by
          simp only [Nat.cast_zero, Int.cast_zero, zero_mul, sub_zero] at hdiff
          have h1 : (k₁ : ℝ) * (n₂ : ℝ) ≤ 4 * Δ₂ * (N : ℝ) := by
            have := abs_of_nonneg (show (0 : ℝ) ≤ (k₁ : ℝ) * (n₂ : ℝ) by positivity)
            simpa [this] using hdiff
          have h2 : (N : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂.1
          have h3 : (k₁ : ℝ) * (N : ℝ) ≤ 2 * (N : ℝ) := by nlinarith
          have h4 : (k₁ : ℝ) ≤ 2 := by nlinarith
          exact_mod_cast h4
        simp only [S2, Finset.mem_product, Finset.mem_Ioc, Finset.mem_singleton, Finset.mem_Icc]
        exact ⟨hn₁, hn₂, ⟨Nat.zero_le _, hk₁_le⟩, trivial⟩
    have hcard_le : Q0.card ≤ S1.card + S2.card :=
      (Finset.card_le_card hsub0).trans (Finset.card_union_le S1 S2)
    have h2N : 2 * N - N = N := by omega
    have hS1 : S1.card = 3 * N * N := by
      simp [S1, Nat.card_Ioc, Nat.card_Icc, h2N]; ring
    have hS2 : S2.card = 3 * N * N := by
      simp [S2, Nat.card_Ioc, Nat.card_Icc, h2N]; ring
    rw [hS1, hS2] at hcard_le
    have hcast : (Q0.card : ℝ) ≤ ((3 * N * N + 3 * N * N : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at hcast; linarith
  have hQp_card : (Qp.card : ℝ) ≤
      (8 * Δ₂ * (N : ℝ) + 1) * (2 * (N : ℝ) ^ 2) * ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := by
    let M : ℕ := ⌊4 * Δ₂ * (N : ℝ)⌋₊
    let I_m : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    let f : ℕ × ℕ × ℕ × ℕ → ℤ × ℕ × ℕ := fun q =>
      ((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ), q.2.1, q.2.2.1)
    let T : Finset (ℤ × ℕ × ℕ) := I_m ×ˢ Finset.Ioc N (2 * N) ×ˢ Finset.Icc 1 (2 * N)
    have hmaps : ∀ q ∈ Qp, f q ∈ T := by
      intro ⟨n₁, n₂, k₁, k₂⟩ hq
      obtain ⟨hqQ, ⟨hk₁1, _⟩⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqmem, hdiff⟩ := Finset.mem_filter.mp hqQ
      simp only [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc] at hqmem
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr hqmem.2.1,
        Finset.mem_Icc.mpr ⟨hk₁1, hqmem.2.2.1.2⟩⟩⟩
      simp only [I_m, Finset.mem_Icc]
      set d : ℤ := (k₁ : ℤ) * (n₂ : ℤ) - (k₂ : ℤ) * (n₁ : ℤ)
      have habs_le : |(d : ℝ)| ≤ 4 * Δ₂ * (N : ℝ) := by
        simpa [d] using hdiff
      have hnat_le : d.natAbs ≤ M := by
        refine Nat.le_floor ?_
        have hcast : (d.natAbs : ℝ) = |(d : ℝ)| := by
          rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
        rwa [hcast]
      have habs_int : |d| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hnat_le
      exact abs_le.mp habs_int
    have hfiber : ∀ t ∈ T, ((Qp.filter (fun q => f q = t)).card : ℝ) ≤
        (2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε := by
      rintro ⟨m, n₂, k₁⟩ _
      by_cases hne : (Qp.filter (fun q => f q = (m, n₂, k₁))).Nonempty
      · obtain ⟨⟨n₁₀, n₂₀, k₁₀, k₂₀⟩, hq₀⟩ := hne
        obtain ⟨hq₀', hf₀⟩ := Finset.mem_filter.mp hq₀
        obtain ⟨hq₀Q, ⟨_, hk₂₀1⟩⟩ := Finset.mem_filter.mp hq₀'
        obtain ⟨hq₀mem, _⟩ := Finset.mem_filter.mp hq₀Q
        simp only [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc] at hq₀mem
        simp only [f, Prod.mk.injEq] at hf₀
        obtain ⟨hm₀, hn₂eq, hk₁eq⟩ := hf₀
        dsimp only at hk₂₀1
        let u : ℕ := k₂₀ * n₁₀
        have hu_pos : 1 ≤ u := by
          dsimp [u]
          exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
        have hu_cast : (u : ℤ) = (k₁ : ℤ) * (n₂ : ℤ) - m := by
          dsimp [u]; rw [← hn₂eq, ← hk₁eq]; linarith
        have hu_le : (u : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
          have hle : u ≤ (2 * N) * (2 * N) :=
            Nat.mul_le_mul hq₀mem.2.2.2.2 hq₀mem.1.2
          have hcast : (u : ℝ) ≤ (((2 * N) * (2 * N) : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at hcast; linarith
        have hinj : (Qp.filter (fun q => f q = (m, n₂, k₁))).card ≤ u.divisors.card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
          · intro ⟨n₁, n₂', k₁', k₂⟩ hq
            obtain ⟨hq', hf⟩ := Finset.mem_filter.mp hq
            simp only [f, Prod.mk.injEq] at hf
            obtain ⟨hm, hn2', hk1'⟩ := hf
            have hprod : k₂ * n₁ = u := by
              have : ((k₂ * n₁ : ℕ) : ℤ) = (u : ℤ) := by
                rw [Nat.cast_mul, hu_cast, ← hn2', ← hk1']; linarith
              exact_mod_cast this
            exact Nat.mem_divisors.mpr ⟨⟨k₂, by linarith⟩, by omega⟩
          · intro ⟨a₁, a₂, a₃, a₄⟩ ha ⟨b₁, b₂, b₃, b₄⟩ hb hab
            simp only at hab
            subst hab
            obtain ⟨ha', hfa⟩ := Finset.mem_filter.mp ha
            obtain ⟨hb', hfb⟩ := Finset.mem_filter.mp hb
            obtain ⟨haQ, _⟩ := Finset.mem_filter.mp ha'
            obtain ⟨hamem, _⟩ := Finset.mem_filter.mp haQ
            simp only [Finset.mem_product, Finset.mem_Ioc] at hamem
            simp only [f, Prod.mk.injEq] at hfa hfb
            obtain ⟨hma, ha2, ha3⟩ := hfa
            obtain ⟨hmb, hb2, hb3⟩ := hfb
            have ha1pos : (0 : ℤ) < (a₁ : ℤ) := by omega
            have h4 : (a₄ : ℤ) * (a₁ : ℤ) = (b₄ : ℤ) * (a₁ : ℤ) := by
              rw [ha2, ha3] at hma; rw [hb2, hb3] at hmb; linarith
            have h4' : a₄ = b₄ := by
              have := mul_right_cancel₀ ha1pos.ne' h4
              exact_mod_cast this
            rw [ha2, ← hb2, ha3, ← hb3, h4']
        calc ((Qp.filter (fun q => f q = (m, n₂, k₁))).card : ℝ)
            ≤ (u.divisors.card : ℝ) := by exact_mod_cast hinj
          _ ≤ Cτ * (u : ℝ) ^ (ε / 2) := hCτ u hu_pos
          _ ≤ Cτ * (4 * (N : ℝ) ^ 2) ^ (ε / 2) := by gcongr
          _ = (2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε := by
              have h4 : (4 : ℝ) * (N : ℝ) ^ 2 = ((2 : ℝ) * (N : ℝ)) ^ 2 := by ring
              rw [h4, ← Real.rpow_natCast ((2 : ℝ) * (N : ℝ)) 2,
                ← Real.rpow_mul (by positivity)]
              have h2e : ((2 : ℕ) : ℝ) * (ε / 2) = ε := by push_cast; ring
              rw [h2e, Real.mul_rpow (by positivity) (by positivity)]
              ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hsum_eq : Qp.card = ∑ t ∈ T, (Qp.filter (fun q => f q = t)).card := by
      have h1 : Qp.card = ∑ t ∈ T, ∑ q ∈ Qp, if f q = t then 1 else 0 := by
        rw [Finset.sum_comm]
        calc Qp.card = ∑ _q ∈ Qp, 1 := by simp
          _ = ∑ q ∈ Qp, ∑ t ∈ T, if f q = t then 1 else 0 := by
              refine Finset.sum_congr rfl fun q hq => ?_
              simp [hmaps q hq]
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    have hT_card : (T.card : ℝ) ≤ (8 * Δ₂ * (N : ℝ) + 1) * (2 * (N : ℝ) ^ 2) := by
      have hc : T.card = I_m.card * (Finset.Ioc N (2 * N)).card * (Finset.Icc 1 (2 * N)).card := by
        simp [T, Finset.card_product]; ring
      rw [hc]
      have hIm : (I_m.card : ℝ) ≤ 8 * Δ₂ * (N : ℝ) + 1 := by
        have h1 : I_m.card = 2 * M + 1 := by
          simp only [I_m, Int.card_Icc]; omega
        rw [h1]
        have hM : (M : ℝ) ≤ 4 * Δ₂ * (N : ℝ) := Nat.floor_le (by positivity)
        push_cast; linarith
      have hN1 : ((Finset.Ioc N (2 * N)).card : ℝ) = (N : ℝ) := by
        rw [Nat.card_Ioc]; have : 2 * N - N = N := by omega
        rw [this]
      have hN2 : ((Finset.Icc 1 (2 * N)).card : ℝ) = 2 * (N : ℝ) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
      push_cast
      rw [hN1, hN2]
      calc (I_m.card : ℝ) * (N : ℝ) * (2 * (N : ℝ))
          = (I_m.card : ℝ) * (2 * (N : ℝ) ^ 2) := by ring
        _ ≤ (8 * Δ₂ * (N : ℝ) + 1) * (2 * (N : ℝ) ^ 2) := by gcongr
    calc (Qp.card : ℝ)
        = ∑ t ∈ T, ((Qp.filter (fun q => f q = t)).card : ℝ) := by rw [hsum_eq, Nat.cast_sum]
      _ ≤ ∑ _t ∈ T, ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := Finset.sum_le_sum hfiber
      _ = (T.card : ℝ) * ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * Δ₂ * (N : ℝ) + 1) * (2 * (N : ℝ) ^ 2) * ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := by
          gcongr
  have hQ_le : (Q.card : ℝ) ≤ (Q0.card : ℝ) + (Qp.card : ℝ) := by
    have := (Finset.card_le_card hQsub).trans (Finset.card_union_le Q0 Qp)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
  have hN2e : (N : ℝ) ^ 2 * (N : ℝ) ^ ε = (N : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; norm_cast
  have hterm1 : (Q0.card : ℝ) ≤ 6 * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by
    calc (Q0.card : ℝ) ≤ 6 * (N : ℝ) ^ 2 := hQ0_card
      _ = 6 * 1 * ((N : ℝ) ^ 2 * 1) := by ring
      _ ≤ 6 * (Δ₂ * (N : ℝ) + 1) * ((N : ℝ) ^ 2 * (N : ℝ) ^ ε) := by
          gcongr; linarith [mul_nonneg hΔ0 hNpos.le]
      _ = 6 * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by rw [hN2e]
  have hterm2 : (Qp.card : ℝ) ≤
      (16 * (2 : ℝ) ^ ε * Cτ) * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by
    have h8 : 8 * Δ₂ * (N : ℝ) + 1 ≤ 8 * (Δ₂ * (N : ℝ) + 1) := by linarith
    calc (Qp.card : ℝ)
        ≤ (8 * Δ₂ * (N : ℝ) + 1) * (2 * (N : ℝ) ^ 2) * ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := hQp_card
      _ ≤ (8 * (Δ₂ * (N : ℝ) + 1)) * (2 * (N : ℝ) ^ 2) * ((2 : ℝ) ^ ε * Cτ * (N : ℝ) ^ ε) := by
          gcongr
      _ = (16 * (2 : ℝ) ^ ε * Cτ) * (Δ₂ * (N : ℝ) + 1) * ((N : ℝ) ^ 2 * (N : ℝ) ^ ε) := by ring
      _ = (16 * (2 : ℝ) ^ ε * Cτ) * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by rw [hN2e]
  dsimp [C]
  linarith

private lemma measure_distToInt_pair_sum_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ₁ Δ₂ : ℝ), 1 ≤ N → 0 < Δ₁ → Δ₁ ≤ Δ₂ → Δ₂ ≤ 1 / 2 →
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
          distToInt (α * (n₁ : ℝ)) ≤ Δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ₂} ≤
        C * (Δ₁ / (N : ℝ)) * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by
  obtain ⟨Cq, hCqpos, hCq⟩ := count_quadruples_bound ε hε
  refine ⟨2 * Cq, by positivity, fun N Δ₁ Δ₂ hN hΔ₁ hΔ₁₂ hΔ₂ => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let goodK (n₁ n₂ : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun kk =>
      |((kk.1 : ℤ) * (n₂ : ℤ) - (kk.2 : ℤ) * (n₁ : ℤ) : ℝ)| ≤ 4 * Δ₂ * (N : ℝ))
  have hsingle : ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
        distToInt (α * (n₁ : ℝ)) ≤ Δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ₂} ≤
      ((goodK n₁ n₂).card : ℝ) * (2 * Δ₁ / (N : ℝ)) := by
    intro n₁ hn₁ n₂ hn₂
    have hn₁_lt : N < n₁ := (Finset.mem_Ioc.mp hn₁).1
    have hn₁_le : n₁ ≤ 2 * N := (Finset.mem_Ioc.mp hn₁).2
    have hn₂_le : n₂ ≤ 2 * N := (Finset.mem_Ioc.mp hn₂).2
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
    have hsub : {α ∈ Set.Icc (0 : ℝ) 1 |
        distToInt (α * (n₁ : ℝ)) ≤ Δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ₂} ⊆
        ⋃ kk ∈ goodK n₁ n₂,
          Set.Icc (((kk.1 : ℝ) - Δ₁) / (n₁ : ℝ)) (((kk.1 : ℝ) + Δ₁) / (n₁ : ℝ)) := by
      intro α hα
      obtain ⟨⟨hα0, hα1⟩, hd₁, hd₂⟩ := hα
      obtain ⟨k₁, hk₁⟩ := distToInt_le_iff.mp hd₁
      obtain ⟨k₂, hk₂⟩ := distToInt_le_iff.mp hd₂
      have hk₁_nn : 0 ≤ k₁ := by
        have h1 : α * (n₁ : ℝ) - Δ₁ ≤ (k₁ : ℝ) := by linarith [(abs_le.mp hk₁).2]
        have h2 : ((-1 : ℤ) : ℝ) < (k₁ : ℝ) := by push_cast; nlinarith
        have h3 : (-1 : ℤ) < k₁ := by exact_mod_cast h2
        omega
      have hk₂_nn : 0 ≤ k₂ := by
        have h1 : α * (n₂ : ℝ) - Δ₂ ≤ (k₂ : ℝ) := by linarith [(abs_le.mp hk₂).2]
        have h2 : ((-1 : ℤ) : ℝ) < (k₂ : ℝ) := by push_cast; nlinarith
        have h3 : (-1 : ℤ) < k₂ := by exact_mod_cast h2
        omega
      have hk₁_le : k₁ ≤ (2 * N : ℤ) := by
        have h1 : (k₁ : ℝ) ≤ α * (n₁ : ℝ) + Δ₁ := by linarith [(abs_le.mp hk₁).1]
        have h2 : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn₁_le
        have h3 : (k₁ : ℝ) < ((2 * N : ℤ) : ℝ) + 1 := by push_cast; nlinarith
        have h4 : k₁ < (2 * N : ℤ) + 1 := by exact_mod_cast h3
        omega
      have hk₂_le : k₂ ≤ (2 * N : ℤ) := by
        have h1 : (k₂ : ℝ) ≤ α * (n₂ : ℝ) + Δ₂ := by linarith [(abs_le.mp hk₂).1]
        have h2 : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn₂_le
        have h3 : (k₂ : ℝ) < ((2 * N : ℤ) : ℝ) + 1 := by push_cast; nlinarith
        have h4 : k₂ < (2 * N : ℤ) + 1 := by exact_mod_cast h3
        omega
      let j₁ := k₁.toNat
      let j₂ := k₂.toNat
      have hj₁ : (j₁ : ℤ) = k₁ := Int.toNat_of_nonneg hk₁_nn
      have hj₂ : (j₂ : ℤ) = k₂ := Int.toNat_of_nonneg hk₂_nn
      refine Set.mem_biUnion (x := (j₁, j₂)) ?_ ?_
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
           Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩, ?_⟩
        rw [hj₁, hj₂]
        have hid : (k₁ : ℝ) * ((n₂ : ℤ) : ℝ) - (k₂ : ℝ) * ((n₁ : ℤ) : ℝ) =
            ((k₁ : ℝ) - α * (n₁ : ℝ)) * (n₂ : ℝ) + (α * (n₂ : ℝ) - (k₂ : ℝ)) * (n₁ : ℝ) := by
          push_cast; ring
        rw [hid]
        have hn₁r : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn₁_le
        have hn₂r : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn₂_le
        calc |((k₁ : ℝ) - α * (n₁ : ℝ)) * (n₂ : ℝ) + (α * (n₂ : ℝ) - (k₂ : ℝ)) * (n₁ : ℝ)|
            ≤ |((k₁ : ℝ) - α * (n₁ : ℝ)) * (n₂ : ℝ)| + |(α * (n₂ : ℝ) - (k₂ : ℝ)) * (n₁ : ℝ)| :=
              abs_add_le _ _
          _ = |α * (n₁ : ℝ) - (k₁ : ℝ)| * (n₂ : ℝ) + |α * (n₂ : ℝ) - (k₂ : ℝ)| * (n₁ : ℝ) := by
              rw [abs_mul, abs_mul, abs_sub_comm (k₁ : ℝ),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n₂),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n₁)]
          _ ≤ Δ₁ * (2 * (N : ℝ)) + Δ₂ * (2 * (N : ℝ)) := by gcongr; linarith
          _ ≤ 4 * Δ₂ * (N : ℝ) := by nlinarith
      · have hj₁r : (j₁ : ℝ) = (k₁ : ℝ) := by exact_mod_cast hj₁
        rw [Set.mem_Icc, hj₁r, div_le_iff₀ hn₁_pos, le_div_iff₀ hn₁_pos]
        exact ⟨by linarith [(abs_le.mp hk₁).1], by linarith [(abs_le.mp hk₁).2]⟩
    have hfin : volume (⋃ kk ∈ goodK n₁ n₂,
        Set.Icc (((kk.1 : ℝ) - Δ₁) / (n₁ : ℝ)) (((kk.1 : ℝ) + Δ₁) / (n₁ : ℝ))) ≠ ⊤ := by
      refine ne_of_lt (measure_biUnion_lt_top (Finset.finite_toSet _) fun _ _ => measure_Icc_lt_top)
    calc volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
          distToInt (α * (n₁ : ℝ)) ≤ Δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ₂}
        ≤ volume.real (⋃ kk ∈ goodK n₁ n₂,
            Set.Icc (((kk.1 : ℝ) - Δ₁) / (n₁ : ℝ)) (((kk.1 : ℝ) + Δ₁) / (n₁ : ℝ))) :=
          measureReal_mono hsub hfin
      _ ≤ ∑ kk ∈ goodK n₁ n₂,
            volume.real (Set.Icc (((kk.1 : ℝ) - Δ₁) / (n₁ : ℝ)) (((kk.1 : ℝ) + Δ₁) / (n₁ : ℝ))) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _kk ∈ goodK n₁ n₂, (2 * Δ₁ / (N : ℝ)) := by
          refine Finset.sum_le_sum fun kk _ => ?_
          rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]
          have hsub_eq : ((kk.1 : ℝ) + Δ₁) / (n₁ : ℝ) - ((kk.1 : ℝ) - Δ₁) / (n₁ : ℝ) =
              2 * Δ₁ / (n₁ : ℝ) := by ring
          rw [hsub_eq]
          gcongr
      _ = ((goodK n₁ n₂).card : ℝ) * (2 * Δ₁ / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_cards : (∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ((goodK n₁ n₂).card : ℝ)) =
      (((Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
        Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun q =>
          |((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ) : ℝ)| ≤
            4 * Δ₂ * (N : ℝ))).card : ℝ) := by
    have hnat : (∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N), (goodK n₁ n₂).card) =
        ((Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
          Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun q =>
            |((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ) : ℝ)| ≤
              4 * Δ₂ * (N : ℝ))).card := by
      simp only [goodK, Finset.card_filter, Finset.sum_product]
    rw [← hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n₁ _ => by rw [Nat.cast_sum]
  calc ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
          distToInt (α * (n₁ : ℝ)) ≤ Δ₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ₂}
      ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ((goodK n₁ n₂).card : ℝ) * (2 * Δ₁ / (N : ℝ)) :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hsingle n₁ hn₁ n₂ hn₂
    _ = (∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ((goodK n₁ n₂).card : ℝ)) * (2 * Δ₁ / (N : ℝ)) := by
        simp_rw [← Finset.sum_mul]
    _ = (((Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N) ×ˢ
          Finset.Icc 0 (2 * N) ×ˢ Finset.Icc 0 (2 * N)).filter (fun q =>
            |((q.2.2.1 : ℤ) * (q.2.1 : ℤ) - (q.2.2.2 : ℤ) * (q.1 : ℤ) : ℝ)| ≤
              4 * Δ₂ * (N : ℝ))).card : ℝ) * (2 * Δ₁ / (N : ℝ)) := by rw [hsum_cards]
    _ ≤ (Cq * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε)) * (2 * Δ₁ / (N : ℝ)) := by
        gcongr; exact hCq N Δ₂ hN (hΔ₁.le.trans hΔ₁₂) hΔ₂
    _ = (2 * Cq) * (Δ₁ / (N : ℝ)) * (Δ₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε) := by ring

private lemma measurableSet_distToInt_le (n : ℕ) (Δ : ℝ) :
    MeasurableSet {α : ℝ | distToInt (α * (n : ℝ)) ≤ Δ} := by
  have heq : {α : ℝ | distToInt (α * (n : ℝ)) ≤ Δ} =
      ⋃ k : ℤ, {α : ℝ | |α * (n : ℝ) - (k : ℝ)| ≤ Δ} := by
    ext α; simp [distToInt_le_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun k => ?_
  exact measurableSet_le
    ((continuous_id.mul continuous_const |>.sub continuous_const).abs.measurable)
    measurable_const

private lemma continuous_dirichletSum (H : ℕ) : Continuous (dirichletSum H) := by
  unfold dirichletSum
  have h : ∀ s : Finset ℤ, Continuous (fun β : ℝ => ∑ h ∈ s, eC (β * (h : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (continuous_eC.comp (continuous_id.mul continuous_const)).add ih
  exact h _

/-- Unconditional form of Iwaniec-Laborde Lemma 5 (valid for all `H ≥ 1`, `N ≥ 1`). -/
theorem lemma5_circle_integral_general :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ H N : ℕ, 1 ≤ H → 1 ≤ N →
          ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
            ∫ α in (0 : ℝ)..1,
              ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
          C * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := by
  intro ε hε
  obtain ⟨Cm, hCmpos, hCm⟩ := measure_distToInt_pair_sum_le ε hε
  obtain ⟨Cl, hClpos, hCl⟩ := natLog_sq_le_rpow ε hε
  let C : ℝ := max 4 (16 * Cm * Cl)
  refine ⟨C, by positivity, fun H N hH hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  by_cases hH1 : H = 1
  · subst hH1
    have hpt : ∀ n₁ n₂ : ℕ,
        ∫ α in (0 : ℝ)..1, ‖dirichletSum 1 (α * (n₂ : ℝ)) * dirichletSum 1 (-α * (n₁ : ℝ))‖ ≤ 4 := by
      intro n₁ n₂
      have hint : IntervalIntegrable (fun α : ℝ =>
          ‖dirichletSum 1 (α * (n₂ : ℝ)) * dirichletSum 1 (-α * (n₁ : ℝ))‖) volume 0 1 :=
        (((continuous_dirichletSum 1).comp (continuous_id.mul continuous_const)).mul
          ((continuous_dirichletSum 1).comp (continuous_id.neg.mul continuous_const))).norm.intervalIntegrable 0 1
      calc ∫ α in (0 : ℝ)..1, ‖dirichletSum 1 (α * (n₂ : ℝ)) * dirichletSum 1 (-α * (n₁ : ℝ))‖
          ≤ ∫ _α in (0 : ℝ)..1, (4 : ℝ) := by
            refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun α _ => ?_
            rw [norm_mul]
            have h1 := norm_dirichletSum_le_two_mul 1 (α * (n₂ : ℝ))
            have h2 := norm_dirichletSum_le_two_mul 1 (-α * (n₁ : ℝ))
            simp only [Nat.cast_one, mul_one] at h1 h2
            nlinarith [norm_nonneg (dirichletSum 1 (α * (n₂ : ℝ))),
              norm_nonneg (dirichletSum 1 (-α * (n₁ : ℝ)))]
        _ = 4 := by simp
    have hsum_le : ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∫ α in (0 : ℝ)..1, ‖dirichletSum 1 (α * (n₂ : ℝ)) * dirichletSum 1 (-α * (n₁ : ℝ))‖ ≤
        4 * (N : ℝ) ^ 2 := by
      calc _ ≤ ∑ _n₁ ∈ Finset.Ioc N (2 * N), ∑ _n₂ ∈ Finset.Ioc N (2 * N), (4 : ℝ) :=
            Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => hpt n₁ n₂
        _ = 4 * (N : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            have : 2 * N - N = N := by omega
            rw [this]; ring
    refine hsum_le.trans ?_
    have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
    have hN1e : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
    have hH2e : (1 : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) ^ ε :=
      Real.one_le_rpow (by norm_num) hε.le
    have hNH : (N : ℝ) ≤ (N : ℝ) + ((1 : ℕ) : ℝ) := by simp
    have hpow : (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq (N : ℝ)
    rw [hpow]
    calc 4 * ((N : ℝ) * (N : ℝ))
        ≤ C * (((N : ℝ) + ((1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 + ε)) * 1 := by
          rw [mul_one]
          have hmul : (N : ℝ) * (N : ℝ) ≤ ((N : ℝ) + ((1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 + ε) :=
            mul_le_mul hNH hN1e hNpos.le (by positivity)
          exact mul_le_mul hC4 hmul (by positivity) (by positivity)
      _ ≤ C * (((N : ℝ) + ((1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 + ε)) * (((1 : ℕ) : ℝ) + 1) ^ ε := by
          gcongr
      _ = C * (((N : ℝ) + ((1 : ℕ) : ℝ)) * (N : ℝ) ^ (1 + ε) * (((1 : ℕ) : ℝ) + 1) ^ ε) := by ring
  · have hH2 : 2 ≤ H := by omega
    let K : ℕ := Nat.log 2 H
    have hK1 : 1 ≤ K := Nat.log_pos one_lt_two hH2
    let Δ : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
    have hΔpos : ∀ j, 0 < Δ j := fun j => by dsimp [Δ]; positivity
    have hΔhalf : ∀ j ∈ Finset.Icc 1 K, Δ j ≤ 1 / 2 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
        _ = 1 / 2 := pow_one _
    have hΔH : ∀ j ∈ Finset.Icc 1 K, (Δ j)⁻¹ ≤ (H : ℝ) := by
      intro j hj
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have h1 : (Δ j)⁻¹ = (2 : ℝ) ^ j := by dsimp [Δ]; rw [one_div, inv_pow, inv_inv]
      rw [h1]
      have h2 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
      have h3 : 2 ^ K ≤ H := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast h2.trans h3
    have hcover : ∀ u : ℝ, (H : ℝ)⁻¹ ≤ u → u ≤ 1 / 2 →
        ∃ j ∈ Finset.Icc 1 K, Δ j / 2 < u ∧ u ≤ Δ j := by
      intro u hu1 hu2
      have hKlt : (1 / 2 : ℝ) ^ (K + 1) < (H : ℝ)⁻¹ := by
        have hlt : H < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two H
        have hltR : (H : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hlt
        rw [one_div, inv_pow]
        exact inv_strictAnti₀ hHpos hltR
      have hlt_u : Δ (K + 1) < u := lt_of_lt_of_le hKlt hu1
      have hex : ∃ j, j ∈ Finset.Icc 1 K ∧ Δ (j + 1) < u ∧ u ≤ Δ j := by
        have hS : (Finset.Icc 1 K).filter (fun j => u ≤ Δ j) |>.Nonempty :=
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, by simpa [Δ] using hu2⟩⟩
        let j := ((Finset.Icc 1 K).filter (fun j => u ≤ Δ j)).max' hS
        have hjmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
        refine ⟨j, hjmem.1, ?_, hjmem.2⟩
        by_contra hle; push Not at hle
        by_cases hjK : j = K
        · rw [hjK] at hle; linarith
        · have hj1mem : j + 1 ∈ (Finset.Icc 1 K).filter (fun i => u ≤ Δ i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
              by have := (Finset.mem_Icc.mp hjmem.1).2; omega⟩, hle⟩
          have := Finset.le_max' _ _ hj1mem
          omega
      obtain ⟨j, hj, h1, h2⟩ := hex
      refine ⟨j, hj, ?_, h2⟩
      have : Δ (j + 1) = Δ j / 2 := by dsimp [Δ]; rw [pow_succ]; ring
      rwa [← this]
    have hpt_bound : ∀ n₁ n₂ : ℕ, ∀ α : ℝ,
        ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
        ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
          (16 / (Δ j₁ * Δ j₂)) *
            Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
              distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α := by
      intro n₁ n₂ α
      have hHhalf : (H : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast hH2)
      let u₁ := max ((H : ℝ)⁻¹) (distToInt (-α * (n₁ : ℝ)))
      let u₂ := max ((H : ℝ)⁻¹) (distToInt (α * (n₂ : ℝ)))
      have hu₁_lb : (H : ℝ)⁻¹ ≤ u₁ := le_max_left _ _
      have hu₁_ub : u₁ ≤ 1 / 2 := max_le hHhalf (distToInt_le_half _)
      have hu₂_lb : (H : ℝ)⁻¹ ≤ u₂ := le_max_left _ _
      have hu₂_ub : u₂ ≤ 1 / 2 := max_le hHhalf (distToInt_le_half _)
      obtain ⟨j₁, hj₁, h1a, h1b⟩ := hcover u₁ hu₁_lb hu₁_ub
      obtain ⟨j₂, hj₂, h2a, h2b⟩ := hcover u₂ hu₂_lb hu₂_ub
      have hnn : ∀ i₁ ∈ Finset.Icc 1 K, ∀ i₂ ∈ Finset.Icc 1 K,
          0 ≤ (16 / (Δ i₁ * Δ i₂)) *
            Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ i₁ ∧
              distToInt (α * (n₂ : ℝ)) ≤ Δ i₂} (fun _ => (1 : ℝ)) α := by
        intro i₁ _ i₂ _
        refine mul_nonneg (by positivity) ?_
        unfold Set.indicator; split_ifs <;> norm_num
      have hmem : α ∈ {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
          distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} := by
        refine ⟨?_, (le_max_right _ _).trans h2b⟩
        have hneg : distToInt (α * (n₁ : ℝ)) = distToInt (-α * (n₁ : ℝ)) := by
          rw [← distToInt_neg]; congr 1; ring
        rw [hneg]; exact (le_max_right _ _).trans h1b
      have hterm_ge : ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
          16 / (Δ j₁ * Δ j₂) := by
        rw [norm_mul]
        have hb1 := norm_dirichletSum_le_inv_max hH (-α * (n₁ : ℝ))
        have hb2 := norm_dirichletSum_le_inv_max hH (α * (n₂ : ℝ))
        have hu₁pos : 0 < u₁ := lt_of_lt_of_le (inv_pos.mpr hHpos) hu₁_lb
        have hu₂pos : 0 < u₂ := lt_of_lt_of_le (inv_pos.mpr hHpos) hu₂_lb
        calc ‖dirichletSum H (α * (n₂ : ℝ))‖ * ‖dirichletSum H (-α * (n₁ : ℝ))‖
            ≤ (2 / u₂) * (2 / u₁) :=
              mul_le_mul hb2 hb1 (norm_nonneg _) (by positivity)
          _ ≤ (2 / (Δ j₂ / 2)) * (2 / (Δ j₁ / 2)) := by
              gcongr
          _ = 16 / (Δ j₁ * Δ j₂) := by
              field_simp [(hΔpos j₁).ne', (hΔpos j₂).ne']; ring
      have hsingle_le : (16 / (Δ j₁ * Δ j₂)) *
          Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
            distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α ≤
          ∑ i₁ ∈ Finset.Icc 1 K, ∑ i₂ ∈ Finset.Icc 1 K,
            (16 / (Δ i₁ * Δ i₂)) *
              Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ i₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ i₂} (fun _ => (1 : ℝ)) α := by
        refine le_trans (Finset.single_le_sum (f := fun i₂ => _) (fun i₂ hi₂ => hnn j₁ hj₁ i₂ hi₂) hj₂) ?_
        exact Finset.single_le_sum (f := fun i₁ => ∑ i₂ ∈ Finset.Icc 1 K, _)
          (fun i₁ hi₁ => Finset.sum_nonneg fun i₂ hi₂ => hnn i₁ hi₁ i₂ hi₂) hj₁
      rw [Set.indicator_of_mem hmem, mul_one] at hsingle_le
      exact hterm_ge.trans hsingle_le
    have hint_pair : ∀ n₁ n₂ : ℕ,
        ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
        ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
          (16 / (Δ j₁ * Δ j₂)) *
            volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
              distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} := by
      intro n₁ n₂
      have hint_lhs : IntervalIntegrable (fun α : ℝ =>
          ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖) volume 0 1 :=
        (((continuous_dirichletSum H).comp (continuous_id.mul continuous_const)).mul
          ((continuous_dirichletSum H).comp (continuous_id.neg.mul continuous_const))).norm.intervalIntegrable 0 1
      have hint_term : ∀ j₁ j₂ : ℕ, IntervalIntegrable (fun α : ℝ =>
          (16 / (Δ j₁ * Δ j₂)) *
            Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
              distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α) volume 0 1 := by
        intro j₁ j₂
        have hm : MeasurableSet {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
            distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} :=
          (measurableSet_distToInt_le n₁ (Δ j₁)).inter (measurableSet_distToInt_le n₂ (Δ j₂))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hm).const_mul _
      have hint_inner : ∀ j₁ : ℕ, IntervalIntegrable (fun α : ℝ =>
          ∑ j₂ ∈ Finset.Icc 1 K,
            (16 / (Δ j₁ * Δ j₂)) *
              Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α) volume 0 1 := fun j₁ => by
        have hfun : (fun α : ℝ => ∑ j₂ ∈ Finset.Icc 1 K,
            (16 / (Δ j₁ * Δ j₂)) *
              Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α) =
            ∑ j₂ ∈ Finset.Icc 1 K, fun α : ℝ =>
              (16 / (Δ j₁ * Δ j₂)) *
                Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                  distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α := by
          ext α; simp
        rw [hfun]
        exact IntervalIntegrable.sum (Finset.Icc 1 K) fun j₂ _ => hint_term j₁ j₂
      have hint_rhs : IntervalIntegrable (fun α : ℝ =>
          ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
            (16 / (Δ j₁ * Δ j₂)) *
              Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α) volume 0 1 := by
        have hfun : (fun α : ℝ => ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
            (16 / (Δ j₁ * Δ j₂)) *
              Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α) =
            ∑ j₁ ∈ Finset.Icc 1 K, fun α : ℝ => ∑ j₂ ∈ Finset.Icc 1 K,
              (16 / (Δ j₁ * Δ j₂)) *
                Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                  distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α := by
          ext α; simp
        rw [hfun]
        exact IntervalIntegrable.sum (Finset.Icc 1 K) fun j₁ _ => hint_inner j₁
      calc ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖
          ≤ ∫ α in (0 : ℝ)..1,
              ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
                (16 / (Δ j₁ * Δ j₂)) *
                  Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                    distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α :=
            intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun α _ =>
              hpt_bound n₁ n₂ α
        _ = ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
              ∫ α in (0 : ℝ)..1, (16 / (Δ j₁ * Δ j₂)) *
                Set.indicator {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                  distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} (fun _ => (1 : ℝ)) α := by
            rw [intervalIntegral.integral_finsetSum fun j₁ _ => hint_inner j₁]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            exact intervalIntegral.integral_finsetSum fun j₂ _ => hint_term j₁ j₂
        _ ≤ ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
              (16 / (Δ j₁ * Δ j₂)) *
                volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
                  distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} := by
            refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
            have hm : MeasurableSet {α : ℝ | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} :=
              (measurableSet_distToInt_le n₁ (Δ j₁)).inter (measurableSet_distToInt_le n₂ (Δ j₂))
            rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real_def, Measure.real_def]
            gcongr
            · exact ne_of_lt (lt_of_le_of_lt
                (measure_mono (μ := volume) (t := Set.Icc (0 : ℝ) 1)
                  (s := {α ∈ Set.Icc (0 : ℝ) 1 | distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧
                    distToInt (α * (n₂ : ℝ)) ≤ Δ j₂})
                  (fun α hα => hα.1)) (measure_Icc_lt_top (μ := volume)))
            · exact fun α hα => ⟨Set.Ioc_subset_Icc_self hα.1, hα.2⟩
    have hdyadic_pair : ∀ j₁ ∈ Finset.Icc 1 K, ∀ j₂ ∈ Finset.Icc 1 K,
        (16 / (Δ j₁ * Δ j₂)) *
          ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
            volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
              distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} ≤
        16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε)) := by
      intro j₁ hj₁ j₂ hj₂
      have hsym : ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → d₂ ≤ 1 / 2 → d₂⁻¹ ≤ (H : ℝ) →
          (16 / (d₁ * d₂)) *
            (Cm * (d₁ / (N : ℝ)) * (d₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε)) ≤
          16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε)) := by
        intro d₁ d₂ hd₁ _ _ hd₂H
        have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ (by assumption)
        have hN_rpow : (N : ℝ) ^ (2 + ε) = (N : ℝ) * (N : ℝ) ^ (1 + ε) := by
          have : (2 : ℝ) + ε = 1 + (1 + ε) := by ring
          rw [this, Real.rpow_add hNpos, Real.rpow_one]
        have hsimp : (16 / (d₁ * d₂)) * (Cm * (d₁ / (N : ℝ)) * (d₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε)) =
            16 * Cm * (((N : ℝ) + d₂⁻¹) * (N : ℝ) ^ (1 + ε)) := by
          rw [hN_rpow]
          field_simp [hd₁.ne', hd₂.ne', hNpos.ne']
        rw [hsimp]
        gcongr
      rcases le_or_gt (Δ j₁) (Δ j₂) with hle | hgt
      · calc _ ≤ (16 / (Δ j₁ * Δ j₂)) *
              (Cm * (Δ j₁ / (N : ℝ)) * (Δ j₂ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε)) := by
              gcongr
              exact hCm N (Δ j₁) (Δ j₂) hN (hΔpos j₁) hle (hΔhalf j₂ hj₂)
          _ ≤ 16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε)) :=
              hsym (Δ j₁) (Δ j₂) (hΔpos j₁) hle (hΔhalf j₂ hj₂) (hΔH j₂ hj₂)
      · have hswap :
            ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
              volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
                distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} =
            ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
              volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
                distToInt (α * (n₁ : ℝ)) ≤ Δ j₂ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₁} := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
          congr 1; ext α; simp [and_comm]
        rw [hswap, mul_comm (Δ j₁) (Δ j₂)]
        calc _ ≤ (16 / (Δ j₂ * Δ j₁)) *
              (Cm * (Δ j₂ / (N : ℝ)) * (Δ j₁ * (N : ℝ) + 1) * (N : ℝ) ^ (2 + ε)) := by
              gcongr
              exact hCm N (Δ j₂) (Δ j₁) hN (hΔpos j₂) hgt.le (hΔhalf j₁ hj₁)
          _ ≤ 16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε)) :=
              hsym (Δ j₂) (Δ j₁) (hΔpos j₂) hgt.le (hΔhalf j₁ hj₁) (hΔH j₁ hj₁)
    calc ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖
        ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
            ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
              (16 / (Δ j₁ * Δ j₂)) *
                volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
                  distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} :=
          Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => hint_pair n₁ n₂
      _ = ∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K,
            (16 / (Δ j₁ * Δ j₂)) *
              ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
                volume.real {α ∈ Set.Icc (0 : ℝ) 1 |
                  distToInt (α * (n₁ : ℝ)) ≤ Δ j₁ ∧ distToInt (α * (n₂ : ℝ)) ≤ Δ j₂} := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext n₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          conv_lhs => arg 2; ext n₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ ∑ _j₁ ∈ Finset.Icc 1 K, ∑ _j₂ ∈ Finset.Icc 1 K,
            16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε)) :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
            hdyadic_pair j₁ hj₁ j₂ hj₂
      _ = (K : ℝ) ^ 2 * (16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ ((K : ℝ) + 1) ^ 2 * (16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε))) := by
          gcongr; linarith
      _ ≤ (Cl * ((H : ℝ) + 1) ^ ε) * (16 * Cm * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε))) := by
          gcongr; exact hCl H hH
      _ = (16 * Cm * Cl) * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := by
          ring
      _ ≤ C * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := by
          gcongr; exact le_max_right _ _

/-- Iwaniec-Laborde Lemma 5 (p. 47, Eq. (15)) under the standing hypothesis `H ≤ N`
(note: for `N = 1`, the diagonal `n₁ = n₂` has Parseval value `2 * H`, so `H ≤ N` is necessary). -/
theorem lemma5_circle_integral :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ H N : ℕ, 1 ≤ H → 1 ≤ N → H ≤ N →
          ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
            ∫ α in (0 : ℝ)..1,
              ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
          C * ((N : ℝ) ^ (2 + ε) * ((H : ℝ) + 1) ^ ε) := by
  intro ε hε
  obtain ⟨C, hCpos, hgen⟩ := lemma5_circle_integral_general ε hε
  refine ⟨2 * C, by positivity, fun H N hH hN hHN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 := hgen H N hH hN
  have hNH : (N : ℝ) + (H : ℝ) ≤ 2 * (N : ℝ) := by
    have : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN
    linarith
  have hpow : (N : ℝ) * (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ (2 + ε) := by
    have : (2 : ℝ) + ε = 1 + (1 + ε) := by ring
    conv_rhs => rw [this, Real.rpow_add hNpos, Real.rpow_one]
  calc _ ≤ C * (((N : ℝ) + (H : ℝ)) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := h1
    _ ≤ C * ((2 * (N : ℝ)) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := by gcongr
    _ = (2 * C) * ((N : ℝ) * (N : ℝ) ^ (1 + ε) * ((H : ℝ) + 1) ^ ε) := by ring
    _ = (2 * C) * ((N : ℝ) ^ (2 + ε) * ((H : ℝ) + 1) ^ ε) := by rw [hpow]


end

end IwaniecLaborde
