import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-! Block (a2): the real-variable part of the minor arcs of Proposition 10.1 at one scale `D`
and the sum over the dyadic scales: the interpolation bound of Lemma 5.6 with the endpoint
norm (10.5), Proposition 7.2 and the model bound give `L^(-E) s_D^(1 - 1/(2R))` per scale, and
Hölder's inequality over the scales with `Σ_D s_D ≤ 5` closes the sum without a loss of `L`.
Owner KTa2b. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P101

/-- `a^θ ≤ a + 1` for `0 ≤ θ ≤ 1`. -/
lemma rpow_le_add_one {a θ : ℝ} (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : a ^ θ ≤ a + 1 := by
  by_cases h1 : a ≤ 1
  · exact (Real.rpow_le_one ha h1 hθ0).trans (by linarith)
  · push Not at h1
    have h2 : a ^ θ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hθ1
    rw [Real.rpow_one] at h2
    linarith

/-- `‖T_R‖ ≤ (C₂ + 15 C₄) X L^(-2R F)` from Proposition 7.2 and the model bound
(as in `KcThm26.MinRed.piece4_single_scale_bound`). -/
lemma TR_le {L C₂ C₄ F : ℝ} {R D Y M N₀ : ℕ} {T_R avgM : ℂ}
    (hX : 0 < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (htrans : ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM‖ ≤
      C₂ * L ^ (-(2 * (R : ℝ)) * F))
    (havg : ‖avgM‖ ≤ 15 * (C₄ * L ^ (-(2 * (R : ℝ)) * F))) :
    ‖T_R‖ ≤ (C₂ + 15 * C₄) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
      L ^ (-(2 * (R : ℝ)) * F) := by
  have hnorm_div : ‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) =
      ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ)‖ := by
    rw [norm_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  have htri := (norm_add_le (T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM)
    avgM).trans (KcThm26.MinRed.my_le_add htrans havg)
  rw [sub_add_cancel, ← hnorm_div, div_le_iff₀ hX] at htri
  linarith

/-- One scale `D`: interpolation (Lemma 5.6) with the endpoint norm (10.5), and the transfer and
model bounds `‖T_R‖ ≤ c X L^(-2RF)`, where `2 C_β - ζs - F = -E`. -/
lemma piece4_D {L C_β ζs F E c₂₄ cMN KL V s S Tn pA ι θ₂ : ℝ} {D Y M N₀ J R k : ℕ}
    (hL : 1 < L) (hc : 0 ≤ c₂₄) (hcMN : 0 ≤ cMN) (hs : 0 ≤ s) (_hζs0 : 0 ≤ ζs)
    (hζs2 : ζs ≤ 2) (hFE : 2 * C_β - ζs - F = -E)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM1 : 1 ≤ M) (hN₀1 : 1 ≤ N₀) (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R)
    (hD_hi : D ≤ (4 * Y) ^ (2 * J)) (hJ_le : (J : ℝ) ≤ L ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂)
    (h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ))
    (hLR : L ^ (1 / (R : ℝ)) ≤ KL)
    (hS0 : 0 ≤ S)
    (hS : S ≤ 8 * cMN * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * L ^ (2 * C_β - ζs) * s)
    (hT0 : 0 ≤ Tn)
    (hT : Tn ≤ c₂₄ * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * L ^ (-(2 * (R : ℝ)) * F))
    (hpA : pA ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ (1 / (2 * (R : ℝ))) *
      S ^ (1 - 1 / (2 * (R : ℝ))) * Tn ^ (1 / (2 * (R : ℝ)))) :
    V ^ 2 / (D : ℝ) * pA ≤
      V ^ 2 * (1040 * Real.exp (9 * (k : ℝ)) * KL * (8 * cMN + 1) * (c₂₄ + 1)) *
        ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * L ^ (-E) * s ^ (1 - 1 / (2 * (R : ℝ))) := by
  have hLpos : 0 < L := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀1
  set X : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) with hXdef
  have hX_pos : 0 < X := by positivity
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθdef
  have hθ_pos : 0 < θ := div_pos one_pos h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    rw [hθdef, div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  -- (DY)^θ ≤ exp(9k), as in piece4_single_scale_bound
  have hDY_rpow : ((D : ℝ) * (Y : ℝ)) ^ θ ≤ Real.exp (9 * (k : ℝ)) := by
    have hDY_le : D * Y ≤ (4 * Y) ^ (2 * J + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hD_hi (by omega : Y ≤ 4 * Y)
    have hlogDY : Real.log ((D : ℝ) * (Y : ℝ)) ≤ 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : Real.log ((D : ℝ) * (Y : ℝ)) ≤
          ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
        calc Real.log ((D : ℝ) * (Y : ℝ))
            ≤ Real.log (((4 * Y : ℕ) : ℝ) ^ (2 * J + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hDY_le)
          _ = ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := Real.log_pow _ _
      have h2J1 : ((2 * J + 1 : ℕ) : ℝ) ≤ 3 * L ^ ι := by
        push_cast
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith only [hJ_le, hJ1r]
      have h2 : ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul h2J1 hlog4Y (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y)))
          (by positivity)
      have h3 : (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith only [h1, h2, h3]
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    rw [hθdef, mul_one_div, div_le_iff₀ h2R_pos]
    have hk0 : (0 : ℝ) ≤ 9 * (k : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h2R_gt.le hk0
    linarith only [hlogDY, this]
  -- the three factors
  have hA : (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ =
      (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β * θ) := by
    rw [show 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) =
        (1040 : ℝ) * ((D : ℝ) * (Y : ℝ)) * L ^ (2 * C_β) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
  have hSθ : S ^ (1 - θ) ≤
      (8 * cMN) ^ (1 - θ) * X ^ (1 - θ) * L ^ ((2 * C_β - ζs) * (1 - θ)) * s ^ (1 - θ) := by
    refine (Real.rpow_le_rpow hS0 hS h1θ).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hs, Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow (by positivity) hX_pos.le, ← Real.rpow_mul hLpos.le]
  have hTθ : Tn ^ θ ≤ c₂₄ ^ θ * X ^ θ * L ^ (-F) := by
    refine (Real.rpow_le_rpow hT0 hT hθ_pos.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow hc hX_pos.le, ← Real.rpow_mul hLpos.le]
    congr 2
    rw [hθdef]; field_simp
  -- the power of L
  have hLexp : L ^ (2 * C_β * θ) * L ^ ((2 * C_β - ζs) * (1 - θ)) * L ^ (-F) ≤ KL * L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    have he : 2 * C_β * θ + (2 * C_β - ζs) * (1 - θ) + -F = ζs * θ + -E := by
      linear_combination hFE
    rw [he, Real.rpow_add hLpos]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL.le ?_) hLR
    rw [hθdef]
    have : ζs * (1 / (2 * (R : ℝ))) = ζs / 2 * (1 / (R : ℝ)) := by field_simp
    rw [this]
    have hRinv : 0 ≤ 1 / (R : ℝ) := by positivity
    nlinarith
  have hX1 : X ^ (1 - θ) * X ^ θ = X := by
    rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
  have h1040 : (1040 : ℝ) ^ θ ≤ 1040 := by
    have := rpow_le_add_one (a := (1040 : ℝ) / 1040) (by norm_num) hθ_pos.le hθ_le1
    have h' : (1040 : ℝ) ^ θ ≤ (1040 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le1
    simpa using h'
  have hcMNθ : (8 * cMN) ^ (1 - θ) ≤ 8 * cMN + 1 :=
    rpow_le_add_one (by positivity) h1θ (by linarith)
  have hcθ : c₂₄ ^ θ ≤ c₂₄ + 1 := rpow_le_add_one hc hθ_pos.le hθ_le1
  have hKL0 : 0 ≤ KL := (Real.rpow_nonneg hLpos.le _).trans hLR
  have hpA' : pA ≤ ((1040 : ℝ) ^ θ * (8 * cMN) ^ (1 - θ) * c₂₄ ^ θ) *
      ((D : ℝ) * (Y : ℝ)) ^ θ * (X ^ (1 - θ) * X ^ θ) *
      (L ^ (2 * C_β * θ) * L ^ ((2 * C_β - ζs) * (1 - θ)) * L ^ (-F)) * s ^ (1 - θ) := by
    refine hpA.trans ?_
    rw [hA]
    calc (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β * θ) * S ^ (1 - θ) * Tn ^ θ
        ≤ (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β * θ) *
            ((8 * cMN) ^ (1 - θ) * X ^ (1 - θ) * L ^ ((2 * C_β - ζs) * (1 - θ)) * s ^ (1 - θ)) *
            (c₂₄ ^ θ * X ^ θ * L ^ (-F)) := by
          gcongr
      _ = _ := by ring
  rw [hX1] at hpA'
  have hP : ((1040 : ℝ) ^ θ * (8 * cMN) ^ (1 - θ) * c₂₄ ^ θ) ≤ 1040 * (8 * cMN + 1) * (c₂₄ + 1) := by
    gcongr
  have hpA'' : pA ≤ (1040 * (8 * cMN + 1) * (c₂₄ + 1)) * Real.exp (9 * (k : ℝ)) * X *
      (KL * L ^ (-E)) * s ^ (1 - θ) := by
    refine hpA'.trans ?_
    gcongr
  have hscal : 0 ≤ V ^ 2 / (D : ℝ) := by positivity
  calc V ^ 2 / (D : ℝ) * pA
      ≤ V ^ 2 / (D : ℝ) * ((1040 * (8 * cMN + 1) * (c₂₄ + 1)) * Real.exp (9 * (k : ℝ)) * X *
          (KL * L ^ (-E)) * s ^ (1 - θ)) := mul_le_mul_of_nonneg_left hpA'' hscal
    _ = _ := by
      rw [hXdef]; field_simp

/-- At most five dyadic scales `D = 2^r` satisfy `DY ≤ 2c ≤ 16 DY`. -/
lemma card_scales_le (R : Finset ℕ) {Y c : ℕ} (hY : 1 ≤ Y) :
    (R.filter (fun r => 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y)).card ≤ 5 := by
  set S := R.filter (fun r => 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y)
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  set r₀ := S.min' h
  have hsub : S ⊆ Finset.Icc r₀ (r₀ + 4) := by
    intro r hr
    have hr0 : r₀ ≤ r := S.min'_le r hr
    have hm : r₀ ∈ S := S.min'_mem h
    have h1 := (Finset.mem_filter.mp hr).2.1
    have h2 := (Finset.mem_filter.mp hm).2.2
    have hpow : 2 ^ r * Y ≤ 2 ^ (r₀ + 4) * Y := by
      calc 2 ^ r * Y ≤ 2 * c := h1
        _ ≤ 2 * (8 * 2 ^ r₀ * Y) := by omega
        _ = 2 ^ (r₀ + 4) * Y := by ring
    have hpow' : 2 ^ r ≤ 2 ^ (r₀ + 4) := Nat.le_of_mul_le_mul_right hpow (by omega)
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow'
    exact Finset.mem_Icc.mpr ⟨hr0, this⟩
  calc S.card ≤ (Finset.Icc r₀ (r₀ + 4)).card := Finset.card_le_card hsub
    _ = 5 := by simp only [Nat.card_Icc]; omega

/-- The sum over the dyadic scales of `s_D` (the label sums of (10.5)). -/
lemma sum_scales_le (R : Finset ℕ) (Pc : ℕ → Prop) [DecidablePred Pc] {Y Mbig : ℕ} (hY : 1 ≤ Y)
    (hbig : ∀ r ∈ R, 8 * 2 ^ r * Y ≤ Mbig) :
    ∑ r ∈ R, ∑ c ∈ (Finset.Icc 1 (8 * 2 ^ r * Y)).filter (fun c => Pc c ∧ 2 ^ r * Y ≤ 2 * c),
        (1 : ℝ) / (c : ℝ) ≤
      5 * ∑ c ∈ (Finset.Icc 1 Mbig).filter Pc, (1 : ℝ) / (c : ℝ) := by
  set B := (Finset.Icc 1 Mbig).filter Pc
  have hstep : ∀ r ∈ R,
      ∑ c ∈ (Finset.Icc 1 (8 * 2 ^ r * Y)).filter (fun c => Pc c ∧ 2 ^ r * Y ≤ 2 * c),
        (1 : ℝ) / (c : ℝ) =
      ∑ c ∈ B, if (2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y) then (1 : ℝ) / (c : ℝ) else 0 := by
    intro r hr
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    have := hbig r hr
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h2.trans this⟩, h3⟩, h4, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hcard := card_scales_le R (c := c) hY
  have : ((R.filter (fun r => 2 ^ r * Y ≤ 2 * c ∧ c ≤ 8 * 2 ^ r * Y)).card : ℝ) ≤ 5 := by
    exact_mod_cast hcard
  nlinarith

/-- Hölder over the scales: `Σ_D s_D^(1-θ) ≤ (Σ_D s_D)^(1-θ) (#D)^θ`. -/
lemma holder_scales {ι' : Type*} (A : Finset ι') (s : ι' → ℝ) (hs : ∀ x ∈ A, 0 ≤ s x)
    {R : ℕ} (hR : 1 ≤ R) :
    ∑ x ∈ A, (s x) ^ (1 - 1 / (2 * (R : ℝ))) ≤
      (∑ x ∈ A, s x) ^ (1 - 1 / (2 * (R : ℝ))) * ((A.card : ℝ)) ^ (1 / (2 * (R : ℝ))) := by
  have h := KcThm26.MinRed.holder_sum_rpow A s (fun _ => (1 : ℝ)) hs (fun _ _ => zero_le_one) hR
  simp only [Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  exact h

end KcSec10.P101
