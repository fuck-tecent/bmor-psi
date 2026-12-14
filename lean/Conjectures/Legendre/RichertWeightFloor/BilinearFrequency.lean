import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Legendre.RichertWeightFloor.BilinearBlock
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearRemainder
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic

section BilinearGrowthPart

namespace LegendreFloor.Bilinear

noncomputable section

private theorem reciprocal_monomial_growth {x K Y u v w a b : ℝ} (n : ℕ)
    (hx : 1 ≤ x) (hK : 0 < K) (hY : 0 < Y) (hKu : K ≤ x ^ u) (hYv : Y ≤ x ^ v)
    (ha : 0 ≤ a - (n : ℝ) * b) (hb : 0 ≤ 1 + b)
    (hw : u * (1 + b) + v * (a - (n : ℝ) * b) ≤ w) :
    K * (Y ^ a * (K / Y ^ n) ^ b) ≤ x ^ w := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hphase : Y ^ a * (K / Y ^ n) ^ b = K ^ b * Y ^ (a - (n : ℝ) * b) := by
    rw [Real.div_rpow hK.le (by positivity), ← Real.rpow_natCast Y n, ← Real.rpow_mul hY.le,
      div_eq_mul_inv, ← Real.rpow_neg hY.le, mul_left_comm, ← Real.rpow_add hY, sub_eq_add_neg]
  have hkpow : K * K ^ b = K ^ (1 + b) := by rw [Real.rpow_add hK, Real.rpow_one]
  rw [hphase, ← mul_assoc, hkpow]
  calc
    _ ≤ (x ^ u) ^ (1 + b) * (x ^ v) ^ (a - (n : ℝ) * b) :=
      mul_le_mul (Real.rpow_le_rpow hK.le hKu hb) (Real.rpow_le_rpow hY.le hYv ha)
        (by positivity) (by positivity)
    _ = x ^ (u * (1 + b) + v * (a - (n : ℝ) * b)) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hw

theorem block_growth {r : ℕ} {τ ε μ ν x K Y : ℝ} (hr : r = 4 ∨ r = 5)
    (hε : 0 < ε) (hτ : 50 * ε ≤ τ) (hτ1 : τ < 1 / 1000) (hx : 16 ≤ x)
    (_hμ : μ ≤ 1 / 2 - τ) (hν : ν ≤ 22 / 100 - τ) (hl : 3 / 4 - τ ≤ μ + 2 * ν)
    (ho : GoodOrder τ μ ν r) (hK : 0 < K) (hY : 10 ≤ Y)
    (hK' : K ≤ x ^ (μ + 2 * ν - 1 / 2 + 2 * ε))
    (hY' : Y ≤ x ^ (1 - μ - 2 * ν)) :
    K * inverseBlockFactor r K Y + Real.sqrt (K * Y) * (Real.log (2 + Y) + 1) +
      K / (x ^ μ) ≤ 1000 * x ^ (μ - ε) := by
  let u := μ + 2 * ν - 1 / 2 + 2 * ε
  let v := 1 - μ - 2 * ν
  let w := μ - ε
  change K ≤ x ^ u at hK'
  change Y ≤ x ^ v at hY'
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hY0 : 0 < Y := by linarith only [hY]
  have hμ0 : 31 / 100 + τ ≤ μ := by linarith only [hl, hν]
  have hKu : K ≤ x ^ w :=
    hK'.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [u, w]; linarith only [hτ, hε, hν]))
  have hf : K * inverseBlockFactor r K Y ≤ 3 * x ^ w := by
    rcases hr with rfl | rfl
    · norm_num [GoodOrder] at ho
      have h1 := reciprocal_monomial_growth (a := 1) (b := 1 / 14) 3 hx1 hK hY0 hK' hY'
        (by norm_num) (by norm_num)
        (show u * (1 + 1 / 14) + v * (1 - (3 : ℝ) * (1 / 14)) ≤ w by
          dsimp [u, v, w]
          linarith only [ho.1, hτ, hε])
      have h2 := reciprocal_monomial_growth (a := 3 / 4) (b := -(1 / 14)) 3 hx1 hK hY0 hK' hY'
        (by norm_num) (by norm_num)
        (show u * (1 + -(1 / 14)) + v * (3 / 4 - (3 : ℝ) * -(1 / 14)) ≤ w by
          dsimp [u, v, w]
          linarith only [ho.2, hτ, hε])
      rw [inverseBlockFactor_fourth, mul_add, mul_add, mul_one]
      simp only [Real.rpow_one] at h1
      linarith only [hKu, h1, h2]
    · norm_num [GoodOrder] at ho
      have h1 := reciprocal_monomial_growth (a := 1) (b := 1 / 30) 4 hx1 hK hY0 hK' hY'
        (by norm_num) (by norm_num)
        (show u * (1 + 1 / 30) + v * (1 - (4 : ℝ) * (1 / 30)) ≤ w by
          dsimp [u, v, w]
          linarith only [ho.1, hτ, hε])
      have h2 := reciprocal_monomial_growth (a := 7 / 8) (b := -(1 / 30)) 4 hx1 hK hY0 hK' hY'
        (by norm_num) (by norm_num)
        (show u * (1 + -(1 / 30)) + v * (7 / 8 - (4 : ℝ) * -(1 / 30)) ≤ w by
          dsimp [u, v, w]
          linarith only [ho.2, hτ, hε])
      rw [inverseBlockFactor_fifth, mul_add, mul_add, mul_one]
      simp only [Real.rpow_one] at h1
      linarith only [hKu, h1, h2]
  have hYsqrt : Y ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    apply hY'.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    dsimp [v]
    linarith only [hl, hτ1]
  have hYsq : Y ^ 2 ≤ x := by
    have h := pow_le_pow_left₀ hY0.le hYsqrt 2
    simpa only [Real.sq_sqrt hx0.le] using h
  have hlogarg : 2 + Y ≤ x := by
    nlinarith only [hYsq, hY, mul_nonneg (sub_nonneg.mpr hY) hY0.le]
  have hlog : Real.log (2 + Y) + 1 ≤ 101 * x ^ (1 / 100 : ℝ) := by
    have h₁ := Real.log_le_log (show 0 < 2 + Y by positivity) hlogarg
    have h₂ := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 100 by norm_num)
    have h₃ := Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    linarith only [h₁, h₂, h₃]
  have hsqrt : Real.sqrt (K * Y) ≤ x ^ (1 / 4 + ε) := by
    calc
      _ ≤ Real.sqrt (x ^ u * x ^ v) :=
        Real.sqrt_le_sqrt (mul_le_mul hK' hY' hY0.le (Real.rpow_nonneg hx0.le _))
      _ = _ := by
        rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        congr 1
        dsimp [u, v]
        ring
  have hlog0 : 0 ≤ Real.log (2 + Y) + 1 := by
    have h := Real.log_nonneg (show 1 ≤ 2 + Y by linarith only [hY])
    linarith only [h]
  have hs : Real.sqrt (K * Y) * (Real.log (2 + Y) + 1) ≤ 101 * x ^ w := by
    calc
      _ ≤ x ^ (1 / 4 + ε) * (101 * x ^ (1 / 100 : ℝ)) :=
        mul_le_mul hsqrt hlog hlog0 (by positivity)
      _ = 101 * x ^ (1 / 4 + ε + 1 / 100) := by
        rw [mul_left_comm, ← Real.rpow_add hx0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by
        dsimp [w]
        linarith only [hμ0, hτ, hε])) (by norm_num)
  have hdiv : K / (x ^ μ) ≤ x ^ w := by
    calc
      _ ≤ x ^ u / x ^ μ := div_le_div_of_nonneg_right hK' (Real.rpow_nonneg hx0.le _)
      _ = x ^ (u - μ) := (Real.rpow_sub hx0 u μ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by
        dsimp [u, w]
        linarith only [hν, hμ0, hτ, hε])
  have hw0 : 0 ≤ x ^ w := Real.rpow_nonneg hx0.le _
  linarith only [hf, hs, hdiv, hw0]

end

end LegendreFloor.Bilinear

end BilinearGrowthPart

section BilinearWideBlockPart

open Finset IwaniecLaborde
namespace LegendreFloor.Bilinear
noncomputable section

/-- A common constant for all the derivative orders in the admissible region. -/
theorem wide_block_exists : ∃ Cb : ℝ, 0 < Cb ∧ WideBlock Cb := by
  obtain ⟨C₄, hC₄, f₄⟩ := dyadic_U_block_bound lemma3PoissonBR 4 (Or.inl rfl)
  obtain ⟨C₅, hC₅, f₅⟩ := dyadic_U_block_bound lemma3PoissonBR 5 (Or.inr rfl)
  refine ⟨max C₄ C₅, by positivity, ?_⟩
  intro τ ε μ ν x r hr hε hτ hτ1 hx hμ hν hl ho M q K K₁ ξ α hm hM hq hK hKK₁ hK₁ hK' hY' hY hTK
  have hxpos : 0 < x := by linarith
  have hKp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hg := block_growth hr hε hτ hτ1 hx hμ hν hl ho hKp hY hK' hY'
  rw [← hm] at hg
  rcases hr with rfl | rfl
  · refine (f₄ M q K K₁ ξ α hM hq hK hKK₁ hK₁ hY hTK).trans ?_
    exact (mul_le_mul_of_nonneg_left hg hC₄.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (f₅ M q K K₁ ξ α hM hq hK hKK₁ hK₁ hY hTK).trans ?_
    exact (mul_le_mul_of_nonneg_left hg hC₅.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end LegendreFloor.Bilinear

end BilinearWideBlockPart

section BilinearTrivialPart

open Finset BigOperators MeasureTheory IwaniecLaborde
open scoped FourierTransform

namespace LegendreFloor.Bilinear
noncomputable section

/- The positive terms of IwaniecLaborde.BilinearDyadic and .BilinearCases,
using smoothing order phiOrderBR (1/10) for the larger second variable. -/
lemma T_pos_wide_bound {C_t : ℝ} (hCt : 0 < C_t)
    (hL3 : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ C_t * (Real.sqrt (T / M) + 1 / M))
    {M N H' : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    {ξ : ℝ} (hξ : 0 < ξ)
    (hTmin : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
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
          phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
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
      have hT_ge : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ T := by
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
        have hMle : (M : ℝ) ≤ (M : ℝ) ^ ((11 : ℝ) / 10) := by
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
      calc |b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ))| * ‖phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) t‖
          ≤ (1 / (N : ℝ) ^ 2) * (C_t * (2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))))) := by
            refine mul_le_mul hb_le ?_ (norm_nonneg _) (by positivity)
            calc ‖phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) t‖
                ≤ C_t * (Real.sqrt (T / (M : ℝ)) + 1 / (M : ℝ)) := hphi
              _ ≤ C_t * (2 * Real.sqrt (T / (M : ℝ))) := by gcongr; linarith
              _ ≤ C_t * (2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by gcongr
        _ = (2 * C_t / (N : ℝ) ^ 2) * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) := by ring
    · simp; positivity
  calc _ ≤ ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          ‖if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
              phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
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

lemma short_case_bound {Ct ε x y ξ : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hx : 16 ≤ x) (hypos : 0 < y) (hξ0 : 0 < ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hTmin : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (hA4 : (M : ℝ) * (N : ℝ) ^ 2 ≤ y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)))
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (2 * (8 * Ct * 64 * Real.sqrt 32)) * (M : ℝ) * x ^ (-(ε / 20)) := by
  intro Hset
  let η : ℝ := ε / 20
  have hxpos : 0 < x := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htr := T_pos_wide_bound hCt hLt hM hN hH' hξ0 hTmin b hb
  have hsqrt_ub : Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))) ≤
      Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η := by
    have h1 : 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)) ≤ 32 * (x / y) * x ^ (2 * η) := by
      calc 4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ))
          ≤ 4 * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * x / ((M : ℝ) * (N : ℝ)) := by gcongr
        _ = 32 * (x / y) * x ^ (2 * η) := by field_simp [hMpos.ne', hNpos.ne', hypos.ne']; ring
    calc Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))
        ≤ Real.sqrt (32 * (x / y) * x ^ (2 * η)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 32 * Real.sqrt (x / y) * Real.sqrt (x ^ (2 * η)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η := by
          rw [Real.sqrt_eq_rpow (x / y), Real.sqrt_eq_rpow (x ^ (2 * η)), ← Real.rpow_mul hxpos.le]
          congr 2; ring
  have hH2_ub : (H' : ℝ) ^ 2 ≤ 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η) := by
    calc (H' : ℝ) ^ 2 ≤ (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH'_le 2
      _ = 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x ^ (2 * η)) ^ 2 := by ring
      _ = 64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η) := by
          rw [← Real.rpow_natCast (x ^ (2 * η)) 2, ← Real.rpow_mul hxpos.le]; congr 2; ring
  have hcomb : ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η) ≤
      (M : ℝ) * x ^ (-η) := by
    have hy52 : y ^ 2 * y ^ ((1 : ℝ) / 2) = y ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]; norm_num
    have hrew : ((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) =
        (M : ℝ) * (((M : ℝ) * (N : ℝ) ^ 2) / y ^ ((5 : ℝ) / 2)) * x ^ ((1 : ℝ) / 2) := by
      rw [Real.div_rpow hxpos.le hypos.le, ← hy52]
      have hy2pos : (0 : ℝ) < y ^ 2 := by positivity
      have hy12pos : (0 : ℝ) < y ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hypos _
      field_simp [hy2pos.ne', hy12pos.ne']
    rw [hrew]
    have hP_div : (M : ℝ) * (N : ℝ) ^ 2 / y ^ ((5 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 2 - 6 * η) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hypos _)]
      dsimp [η]
      linarith only [hA4]
    calc (M : ℝ) * (((M : ℝ) * (N : ℝ) ^ 2) / y ^ ((5 : ℝ) / 2)) * x ^ ((1 : ℝ) / 2) *
          (x ^ (4 * η) * x ^ η)
        ≤ (M : ℝ) * x ^ (-(1 : ℝ) / 2 - 6 * η) * x ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η) := by
          gcongr
      _ = (M : ℝ) * x ^ (-η) := by
          rw [mul_assoc (M : ℝ), mul_assoc (M : ℝ), ← Real.rpow_add hxpos,
            ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
  calc 2 * ‖_‖ ≤ 2 * (8 * Ct * (H' : ℝ) ^ 2 * Real.sqrt (4 * (H' : ℝ) * ξ / ((M : ℝ) * (N : ℝ)))) := by
        gcongr
    _ ≤ 2 * (8 * Ct * (64 * ((M : ℝ) * (N : ℝ) / y) ^ 2 * x ^ (4 * η)) *
          (Real.sqrt 32 * (x / y) ^ ((1 : ℝ) / 2) * x ^ η)) := by gcongr
    _ = (2 * (8 * Ct * 64 * Real.sqrt 32)) *
          (((M : ℝ) * (N : ℝ) / y) ^ 2 * (x / y) ^ ((1 : ℝ) / 2) * (x ^ (4 * η) * x ^ η)) := by ring
    _ ≤ (2 * (8 * Ct * 64 * Real.sqrt 32)) * ((M : ℝ) * x ^ (-η)) := by gcongr
    _ = (2 * (8 * Ct * 64 * Real.sqrt 32)) * (M : ℝ) * x ^ (-η) := by ring


end
end LegendreFloor.Bilinear

end BilinearTrivialPart

section BilinearUPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- Sum the uniform dyadic block estimate over the positive difference frequencies. -/
theorem lemma4_caseB_U_unif {Ct Cl Cb η x ξ K_ub Z : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct) (hCl : 0 < Cl) (hCb : 0 < Cb) (hη : 0 < η) (hZ : 0 < Z)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hlog : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ η)
    (hblk : ∀ (q K K₁ : ℕ) (ξ α : ℝ),
      1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      (K : ℝ) ≤ K_ub →
      ξ / ((q : ℝ) * (M : ℝ)) ≤ x / ((M : ℝ) * (N : ℝ) ^ 2) →
      10 ≤ ξ / ((q : ℝ) * (M : ℝ)) →
      (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (K : ℝ) * ξ / (q : ℝ) →
      ‖∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      Cb * Z)
    (hx : 16 ≤ x) (hξ0 : 0 < ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H')
    (hKmax_le : 4 * (H' : ℝ) * (N : ℝ) ≤ K_ub)
    (hKmax_x : 4 * (H' : ℝ) * (N : ℝ) + 1 ≤ x)
    (hTmin : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)))
    (hY : 80 * ((M : ℝ) * (N : ℝ) ^ 2) ≤ x) (hξlb : x / 2 ≤ ξ)
    (α : ℝ) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Finset.Ioc N (2 * N)) (hn₂ : n₂ ∈ Finset.Ioc N (2 * N)) :
    let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
    ‖∑ k ∈ Finset.Icc 1 (4 * H' * N),
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ)
        ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      2 * Ct * Real.sqrt (x / P) +
      (Cl * x ^ η) * (Cb * Z) := by
  intro P
  have hxpos : 0 < x := by linarith only [hx]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hKub_pos : 0 < K_ub := lt_of_lt_of_le (by positivity) hKmax_le
  let q : ℕ := n₁ * n₂
  have hn₁gt : (N : ℝ) < (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
  have hn₁le : (n₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).2
  have hn₂gt : (N : ℝ) < (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).1
  have hn₂le : (n₂ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂).2
  have hq_lb : (N : ℝ) ^ 2 < (q : ℝ) := by dsimp [q]; push_cast; nlinarith only [hn₁gt, hn₂gt, hNpos]
  have hq_ub : (q : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by dsimp [q]; push_cast; nlinarith only [hn₁le, hn₂le, hNpos]
  have hq1 : 1 ≤ q := by
    have := (Finset.mem_Ioc.mp hn₁).1; have := (Finset.mem_Ioc.mp hn₂).1
    dsimp [q]; exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  let Kmax : ℕ := 4 * H' * N
  have hKmax1 : 1 ≤ Kmax := by dsimp [Kmax]; nlinarith only [hH', hN]
  have hsplit1 : Finset.Icc 1 Kmax = insert 1 (Finset.Icc 2 Kmax) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp)]
  have hk1_bound : ‖eC (-α * ((1 : ℕ) : ℝ)) *
      phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((1 : ℕ) : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      2 * Ct * Real.sqrt (x / P) := by
    rw [norm_mul, norm_eC, one_mul, Nat.cast_one, one_mul]
    let t1 : ℝ := ξ / (q : ℝ)
    have ht1_eq : ξ / ((n₁ : ℝ) * (n₂ : ℝ)) = t1 := by dsimp [t1, q]; push_cast; rfl
    rw [ht1_eq]
    have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
    let T1 : ℝ := (2 / 3) * t1
    have hT1_ge : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ T1 := hTmin.trans (by dsimp [T1, t1]; gcongr)
    have hphi1 := hLt (M : ℝ) T1 t1 (by exact_mod_cast hM) hT1_ge
      (by dsimp [T1]; linarith only [ht1_pos]) (by dsimp [T1]; linarith only [ht1_pos])
    have hT1M : 1 ≤ T1 / (M : ℝ) := by
      rw [one_le_div hMpos]
      have hMle : (M : ℝ) ≤ (M : ℝ) ^ ((11 : ℝ) / 10) := by
        conv_lhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
      exact hMle.trans hT1_ge
    have h1M : 1 / (M : ℝ) ≤ Real.sqrt (T1 / (M : ℝ)) := by
      have h1 : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hMpos]; exact_mod_cast (show 1 ≤ M by omega)
      have h2 : 1 ≤ Real.sqrt (T1 / (M : ℝ)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT1M
      linarith only [h1, h2]
    have hT1_ub : T1 / (M : ℝ) ≤ x / P := by
      have h1 : t1 / (M : ℝ) ≤ x / P := by
        dsimp [t1, P]
        calc ξ / (q : ℝ) / (M : ℝ) = ξ / ((M : ℝ) * (q : ℝ)) := by ring
          _ ≤ x / ((M : ℝ) * (N : ℝ) ^ 2) := by gcongr
      calc T1 / (M : ℝ) = (2 / 3) * (t1 / (M : ℝ)) := by dsimp [T1]; ring
        _ ≤ t1 / (M : ℝ) := by linarith only [div_nonneg ht1_pos.le hMpos.le]
        _ ≤ x / P := h1
    calc ‖phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) t1‖
        ≤ Ct * (Real.sqrt (T1 / (M : ℝ)) + 1 / (M : ℝ)) := hphi1
      _ ≤ Ct * (2 * Real.sqrt (T1 / (M : ℝ))) := by gcongr; linarith only [h1M]
      _ ≤ Ct * (2 * Real.sqrt (x / P)) := by gcongr
      _ = 2 * Ct * Real.sqrt (x / P) := by ring
  have hdyad_bound : ‖∑ k ∈ Finset.Icc 2 Kmax,
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ)
        ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
      (Cl * x ^ η) * (Cb * Z) := by
    rw [sum_Icc_two_eq_sum_dyadic]
    have hblock : ∀ j ∈ Finset.range (Nat.log 2 Kmax + 1),
        ‖∑ k ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax),
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ)
            ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤
        Cb * Z := by
      intro j _
      by_cases hlt : 2 ^ j < Kmax
      · let K := 2 ^ j
        let K₁ := min (2 * K) Kmax
        have hK1 : 1 ≤ K := Nat.one_le_pow j 2 (by norm_num)
        have hKK₁ : K < K₁ := lt_min (by omega) hlt
        have hK₁2 : K₁ ≤ 2 * K := min_le_left _ _
        have hK_le_Kub : (K : ℝ) ≤ K_ub := by
          have h1 : (K : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hlt.le
          have hKm : (Kmax : ℝ) = 4 * (H' : ℝ) * (N : ℝ) := by dsimp [Kmax]; push_cast; ring
          linarith only [h1, hKm, hKmax_le]
        have hTK : (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (K : ℝ) * ξ / (q : ℝ) := by
          have h1 : (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) ≤ ξ / (q : ℝ) := by
            calc (2 / 3) * (ξ / (4 * (N : ℝ) ^ 2)) ≤ 1 * (ξ / (4 * (N : ℝ) ^ 2)) := by gcongr; norm_num
              _ = ξ / (4 * (N : ℝ) ^ 2) := one_mul _
              _ ≤ ξ / (q : ℝ) := by gcongr
          have h2 : ξ / (q : ℝ) ≤ (K : ℝ) * ξ / (q : ℝ) := by
            calc ξ / (q : ℝ) = 1 * ξ / (q : ℝ) := by ring
              _ ≤ (K : ℝ) * ξ / (q : ℝ) := by gcongr; exact_mod_cast hK1
          exact hTmin.trans (h1.trans h2)
        have hrewq : ∀ k : ℕ, (k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)) = (k : ℝ) * ξ / (q : ℝ) := by
          intro k; dsimp [q]; push_cast; rfl
        simp_rw [hrewq]
        have hRq : ξ / ((q : ℝ) * (M : ℝ)) ≤ x / P := by
          dsimp [P]; rw [mul_comm (q : ℝ) (M : ℝ)]; gcongr
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hYq : (10 : ℝ) ≤ ξ / ((q : ℝ) * (M : ℝ)) := by
          apply (le_div_iff₀ (mul_pos hqpos hMpos)).2
          calc
            10 * ((q : ℝ) * (M : ℝ)) ≤ 10 * ((4 * (N : ℝ) ^ 2) * (M : ℝ)) := by gcongr
            _ = (80 * ((M : ℝ) * (N : ℝ) ^ 2)) / 2 := by ring
            _ ≤ x / 2 := by gcongr
            _ ≤ ξ := hξlb
        exact hblk q K K₁ ξ α hq1 hK1 hKK₁ hK₁2 hK_le_Kub hRq hYq hTK
      · have hempty : Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax) = ∅ := by
          ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, norm_zero]
        positivity
    have hlog_le : ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ Cl * x ^ η := by
      have h1 : ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Kmax : ℝ) + 1) ^ 2 := by
        push_cast
        have hge1 : (1 : ℝ) ≤ (Nat.log 2 Kmax : ℝ) + 1 := by
          linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Kmax)]
        nlinarith only [hge1]
      have h2 := hlog Kmax hKmax1
      have h3 : (Kmax : ℝ) + 1 ≤ x := by
        have hKm : (Kmax : ℝ) = 4 * (H' : ℝ) * (N : ℝ) := by dsimp [Kmax]; push_cast; ring
        linarith only [hKm, hKmax_x]
      calc ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) ≤ Cl * ((Kmax : ℝ) + 1) ^ η := h1.trans h2
        _ ≤ Cl * x ^ η := by gcongr
    calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 Kmax + 1),
          ‖∑ k ∈ Finset.Ioc (2 ^ j) (min (2 * 2 ^ j) Kmax),
            eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ)
              ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 Kmax + 1),
          (Cb * Z) := Finset.sum_le_sum hblock
      _ = ((Nat.log 2 Kmax + 1 : ℕ) : ℝ) *
          (Cb * Z) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Cl * x ^ η) *
          (Cb * Z) := by gcongr
  exact (norm_add_le _ _).trans (add_le_add hk1_bound hdyad_bound)

end

end LegendreFloor.Bilinear

end BilinearUPart

section BilinearCirclePart

open Finset BigOperators MeasureTheory IwaniecLaborde
open scoped FourierTransform

namespace LegendreFloor.Bilinear
noncomputable section


/-- The circle-method step from IwaniecLaborde.BilinearCases, with the
dual sum bounded by the second B-process on the long-product range. -/
lemma circle_case_bound {Ct C5 Cl Cb ε τ μ ν x y ξ : ℝ} {M N H' r : ℕ}
    (hCt : 0 < Ct) (hC5 : 0 < C5) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε0 : 0 < ε) (hτ : 50*ε ≤ τ) (hτ1 : τ < 1/1000)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hL5 : ∀ H N : ℕ, 1 ≤ H → 1 ≤ N → H ≤ N →
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
      C5 * ((N : ℝ) ^ (2 + ε / 20) * ((H : ℝ) + 1) ^ (ε / 20)))
    (hlog : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ (ε / 20))
    (hblock : WideBlock Cb)
    (hx : 16 ≤ x) (hxη : (1000 : ℝ) ≤ x ^ (ε / 20))
    (hy : x ^ ((1:ℝ)/2 - ε) ≤ y) (hξlb : x/2 ≤ ξ) (hξx : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H') (hH'_le_N : H' ≤ N)
    (hm : (M : ℝ) = x ^ μ) (hn : (N : ℝ) = x ^ ν)
    (hμ : μ ≤ 1/2 - τ) (hν : ν ≤ 22/100 - τ) (hl : 3/4 - τ ≤ μ + 2*ν)
    (hr : r = 4 ∨ r = 5) (ho : GoodOrder τ μ ν r)
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hH'1_x : (H' : ℝ) + 1 ≤ x)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤
      (2 * C5 * (2 * Ct + Cl * Cb * 1000)) *
        (M : ℝ) * x ^ (-(ε / 20)) := by
  intro Hset
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hξ0 : 0 < ξ := by linarith only [hx, hξlb]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let P : ℝ := (M : ℝ) * (N : ℝ) ^ 2
  let Z : ℝ := 1000 * x ^ (μ - ε)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  obtain ⟨hY, hTmin⟩ := frequency_scales hε0 hτ hτ1 hx hxη hξlb hm hn hμ hν
  obtain ⟨hKmax_le, hKmax_x, hPE⟩ := difference_scales hε0 hτ hτ1 hx hxη hy hm hn hμ hν hH'_le
  let B_U : ℝ := 2 * Ct * Real.sqrt (x / P) + (Cl * x ^ η) * (Cb * Z)
  have hU_unif : ∀ (α : ℝ), ∀ n₁ ∈ Finset.Ioc N (2 * N), ∀ n₂ ∈ Finset.Ioc N (2 * N),
      ‖∑ k ∈ Finset.Icc 1 (4 * H' * N),
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ)
          ((k : ℝ) * ξ / ((n₁ : ℝ) * (n₂ : ℝ)))‖ ≤ B_U := fun α _ hn₁ _ hn₂ =>
    lemma4_caseB_U_unif hCt hCl hCb hηpos hZ hLt hlog
      (fun q K K₁ ξ' α' hq hK hKK₁ hK₁ hKu hYu hYl hTK =>
        hblock hr hε0 hτ hτ1 hx hμ hν hl ho M q K K₁ ξ' α' hm hM hq hK hKK₁ hK₁
          hKu (hYu.trans_eq hPE) hYl hTK)
      hx hξ0 hξx hM hN hH' hKmax_le hKmax_x hTmin hY hξlb α hn₁ hn₂
  have hcirc := T_pos_circle_method_le hN hH' b hb ξ (by dsimp [B_U, Z, P]; positivity) hU_unif
  have hL5_simp : (∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∫ α in (0 : ℝ)..1,
        ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) / (N : ℝ) ^ 2 ≤
      C5 * x ^ (2 * η) := by
    rw [div_le_iff₀ (by positivity)]
    have hN_le_x : (N : ℝ) ≤ x := by
      rw [hn]; simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show ν ≤ 1 by linarith)
    have hNpow : (N : ℝ) ^ (2 + η) = (N : ℝ) ^ 2 * (N : ℝ) ^ η := by
      rw [Real.rpow_add hNpos, Real.rpow_two]
    calc _ ≤ C5 * ((N : ℝ) ^ (2 + η) * ((H' : ℝ) + 1) ^ η) := hL5 H' N hH' hN hH'_le_N
      _ = C5 * ((N : ℝ) ^ η * ((H' : ℝ) + 1) ^ η) * (N : ℝ) ^ 2 := by rw [hNpow]; ring
      _ ≤ C5 * (x ^ η * x ^ η) * (N : ℝ) ^ 2 := by gcongr
      _ = C5 * x ^ (2 * η) * (N : ℝ) ^ 2 := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hBU_comb : x ^ (2 * η) * B_U ≤ (2 * Ct + Cl * Cb * 1000) * (M : ℝ) * x ^ (-η) := by
    dsimp [B_U, P, Z]
    rw [hPE, hm]
    exact block_cost hCt hCl hCb hε0 hτ hτ1 hx hν hl
  calc 2 * ‖_‖ ≤ 2 * ((B_U / (N : ℝ) ^ 2) *
        ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) := by gcongr
    _ = 2 * B_U * ((∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          ∫ α in (0 : ℝ)..1,
            ‖dirichletSum H' (α * (n₂ : ℝ)) * dirichletSum H' (-α * (n₁ : ℝ))‖) / (N : ℝ) ^ 2) := by ring
    _ ≤ 2 * B_U * (C5 * x ^ (2 * η)) := by gcongr
    _ = 2 * C5 * (x ^ (2 * η) * B_U) := by ring
    _ ≤ 2 * C5 * ((2 * Ct + Cl * Cb * 1000) *
          (M : ℝ) * x ^ (-η)) := by gcongr
    _ = (2 * C5 * (2 * Ct + Cl * Cb * 1000)) *
          (M : ℝ) * x ^ (-η) := by ring

end
end LegendreFloor.Bilinear

end BilinearCirclePart

section BilinearFrequencyPart

open Finset BigOperators MeasureTheory IwaniecLaborde
open scoped FourierTransform

namespace LegendreFloor.Bilinear
noncomputable section


/-- Cauchy, the diagonal, then the appropriate off-diagonal estimate.
The common cutoff uses the smoothing order for the longer variable. -/
lemma frequency_bound {Ct Cd C5 Cl Cb ε τ μ ν x y ξ : ℝ} {M N H' : ℕ}
    (hCt : 0 < Ct) (hCd : 0 < Cd) (hC5 : 0 < C5) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε0 : 0 < ε) (hτ : 50 * ε ≤ τ) (hτ1 : τ < 1/1000)
    (hLt : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M))
    (hdiag : ∀ (M N H' r_φ : ℕ) (b : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → 1 ≤ H' → 1 ≤ r_φ → (∀ n, |b n| ≤ 1) →
      let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
      ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
          if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
            ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR r_φ (M : ℝ) 0
          else 0‖ ≤
        Cd * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ (ε / 20))
    (hL5 : ∀ H N : ℕ, 1 ≤ H → 1 ≤ N → H ≤ N →
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ∫ α in (0 : ℝ)..1, ‖dirichletSum H (α * (n₂ : ℝ)) * dirichletSum H (-α * (n₁ : ℝ))‖ ≤
      C5 * ((N : ℝ) ^ (2 + ε / 20) * ((H : ℝ) + 1) ^ (ε / 20)))
    (hlog : ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ Cl * ((K : ℝ) + 1) ^ (ε / 20))
    (hblk : WideBlock Cb)
    (hx : 16 ≤ x) (hxη : (1000 : ℝ) ≤ x ^ (ε / 20))
    (hy1 : x ^ ((1:ℝ)/2 - ε) ≤ y)
    (hξ_lb : x / 2 ≤ ξ) (hξ_ub : ξ ≤ x)
    (hM : 2 ≤ M) (hN : 1 ≤ N) (hH' : 1 ≤ H') (hH'_le_N : H' ≤ N)
    (hMub : (M : ℝ) ≤ y * x ^ (-ε))
    (hm : (M : ℝ) = x ^ μ) (hn : (N : ℝ) = x ^ ν)
    (hμ : μ ≤ 1/2 - τ) (hν : ν ≤ 22/100 - τ)
    (hshape : μ + 2*ν ≤ 3/4 - τ ∨ ∃ r : ℕ, (r = 4 ∨ r = 5) ∧ GoodOrder τ μ ν r)
    (hH'_le : (H' : ℝ) ≤ 8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * (ε / 20)))
    (hH'1_x : (H' : ℝ) + 1 ≤ x)
    (a b : ℕ → ℝ) (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    let Hset := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
    let C_triv : ℝ := 2 * (8 * Ct * 64 * Real.sqrt 32)
    let C_circ : ℝ := 2 * C5 * (2 * Ct + Cl * Cb * 1000)
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
      ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))‖ ≤
      Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40)) := by
  intro Hset C_triv C_circ
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hξ_pos : 0 < ξ := by linarith only [hξ_lb, hxpos]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hTmin := (frequency_scales hε0 hτ hτ1 hx hxη hξ_lb hm hn hμ hν).2
  have hcs := cauchy_schwarz_smooth_S (H' := H') (by omega : 1 ≤ M) hN
    (by unfold phiOrderBR; omega : 1 ≤ phiOrderBR (1 / 10)) a b ha ξ
  have hdiag_est : ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) 0
        else 0‖ ≤ 8 * Cd * (M : ℝ) * x ^ (-η) := by
    have hd1 := hdiag M N H' (phiOrderBR (1 / 10)) b (by omega) hN hH' (by unfold phiOrderBR; omega) hb
    have h2HN : 2 * (H' : ℝ) * (N : ℝ) ≤ x := by
      have hb₁ := (difference_scales hε0 hτ hτ1 hx hxη hy1 hm hn hμ hν hH'_le).2.1
      linarith only [hb₁, hx]
    calc _ ≤ Cd * ((M : ℝ) / (N : ℝ)) * (H' : ℝ) * (2 * (H' : ℝ) * (N : ℝ)) ^ η := hd1
      _ ≤ Cd * ((M : ℝ) / (N : ℝ)) * (8 * ((M : ℝ) * (N : ℝ)) / y * x ^ (2 * η)) * x ^ η := by gcongr
      _ = 8 * Cd * (M : ℝ) * ((M : ℝ) / y) * (x ^ (2 * η) * x ^ η) := by field_simp [hNpos.ne']
      _ ≤ 8 * Cd * (M : ℝ) * x ^ (-ε) * (x ^ (2 * η) * x ^ η) := by
          gcongr; rwa [div_le_iff₀ hypos, mul_comm]
      _ = 8 * Cd * (M : ℝ) * x ^ (-ε + 3 * η) := by
          rw [mul_assoc (8 * Cd * (M : ℝ)), ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2; ring
      _ ≤ 8 * Cd * (M : ℝ) * x ^ (-η) := by gcongr; dsimp [η]; linarith only [hε0]
  have hpos_est : 2 * ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
      ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset,
        if h₂ * (n₁ : ℤ) < h₁ * (n₂ : ℤ) then
          ((b n₁ * b n₂ / ((n₁ : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) *
            phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) (((h₁ : ℝ) / (n₁ : ℝ) - (h₂ : ℝ) / (n₂ : ℝ)) * ξ)
        else 0‖ ≤ max C_triv C_circ * (M : ℝ) * x ^ (-η) := by
    by_cases hshort : μ + 2*ν ≤ 3/4 - τ
    · have hA4 := short_product hε0 hτ hx hy1 hm hn hshort
      have hA := short_case_bound hCt hLt hx hypos hξ_pos hξ_ub hM hN hH' hH'_le hTmin hA4 b hb
      exact hA.trans (by gcongr; exact le_max_left _ _)
    · obtain ⟨r, hr, ho⟩ := hshape.resolve_left hshort
      have hB := circle_case_bound hCt hC5 hCl hCb hε0 hτ hτ1 hLt hL5 hlog hblk hx hxη hy1
        hξ_lb hξ_ub hM hN hH' hH'_le_N hm hn hμ hν (le_of_not_ge hshort) hr ho hH'_le hH'1_x b hb
      exact hB.trans (by gcongr; exact le_max_right _ _)
  let Ssum : ℂ := ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
    ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
  have hS_sq : ‖Ssum‖ ^ 2 ≤ (8 * Cd + max C_triv C_circ) * x ^ (-η) := by
    have h1 : (M : ℝ) * ‖Ssum‖ ^ 2 ≤ (M : ℝ) * ((8 * Cd + max C_triv C_circ) * x ^ (-η)) := by
      dsimp [Ssum]
      linarith only [hcs, hdiag_est, hpos_est]
    exact le_of_mul_le_mul_left h1 hMpos
  have hCS_sq : (Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40))) ^ 2 =
      (8 * Cd + max C_triv C_circ) * x ^ (-η) := by
    have hnn : 0 ≤ 8 * Cd + max C_triv C_circ := by dsimp [C_triv]; positivity
    rw [mul_pow, Real.sq_sqrt hnn, ← Real.rpow_natCast (x ^ (-(ε / 40))) 2, ← Real.rpow_mul hxpos.le]
    congr 2; dsimp [η]; ring
  have hRnn : 0 ≤ Real.sqrt (8 * Cd + max C_triv C_circ) * x ^ (-(ε / 40)) := by positivity
  change ‖Ssum‖ ≤ _
  nlinarith only [hS_sq, hCS_sq, norm_nonneg Ssum, hRnn]

end
end LegendreFloor.Bilinear

end BilinearFrequencyPart
