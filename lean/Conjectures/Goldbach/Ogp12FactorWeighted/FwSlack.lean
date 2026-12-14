import Conjectures.Goldbach.Ogp12FactorWeighted.FwParameters
import Conjectures.Goldbach.Ogp12FactorWeighted.FwScale

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section


structure FwSlack (θ σ α β δ : ℝ) : Prop where
  reg : Region θ σ
  alpha : 1/2 < α
  pos : 0 < δ
  small : 10*δ ≤ β
  wide : 1500*δ + 11*θ ≤ 3/2
  long : 101*δ + θ - σ + 1/2 ≤ α
  fit : 2*(θ+σ) ≤ 1/2-θ-100*δ

variable {X θ σ α β δ F R A B : ℝ}

lemma fw_slack (h : Region θ σ) (ha : 9/16 < α) (hb : 0 < β)
    (hu : 1/2 + (θ - σ) < α) : ∃ δ, FwSlack θ σ α β δ := by
  have he : 0 < min (β/10) (min ((3/2-11*θ)/1500)
      (min ((α-1/2-θ+σ)/101) ((1/2 - 3*θ - 2*σ)/100))) := by
    simp only [lt_min_iff]
    refine ⟨by linarith,by linarith [h.right],by linarith,by linarith [h.upper]⟩
  obtain ⟨δ,hδ,hδ'⟩ := exists_between he
  simp only [lt_min_iff] at hδ'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hδ'
  exact ⟨δ,h,by linarith,hδ,by linarith,by linarith,by linarith,by linarith⟩

def fwSplit (X θ δ : ℝ) := X ^ (1/2-θ-100*δ)

lemma FwSlack.direct (_s : FwSlack θ σ α β δ) (hx : 1 ≤ X) (hf : F = X ^ δ)
    (_hr : 0 ≤ R) (hr' : R ≤ X ^ θ) (hb : 0 ≤ B) (hb' : B ≤ fwSplit X θ δ) :
    F ^ 100 * R * B ≤ X ^ (1/2:ℝ) := by
  have hp : 0 < X := by linarith
  rw [hf, ← Real.rpow_mul_natCast hp.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) hb' hb (by positivity)).trans_eq ?_
  rw [fwSplit, ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

lemma FwSlack.factored (s : FwSlack θ σ α β δ) (hx : 1 ≤ X) (hf : F = X ^ δ)
    (_hr : 0 ≤ R) (hr' : R ≤ X ^ (θ-σ) * F) (hb : 0 ≤ B) (hb' : B ≤ X ^ (1-α)) :
    F ^ 100 * R * B ≤ X ^ (1/2:ℝ) := by
  have hp : 0 < X := by linarith
  rw [hf] at hr' ⊢
  rw [← Real.rpow_mul_natCast hp.le]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) hb' hb (by positivity)) ?_
  rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [s.long])

lemma FwSlack.fit_bound (s : FwSlack θ σ α β δ) (hx : 1 ≤ X)
    {q t : ℕ} (hq : (q:ℝ) ≤ X ^ θ) (ht : (t:ℝ) ≤ X ^ σ) (hb : 0 ≤ B)
    (hb' : fwSplit X θ δ ≤ B ^ 2) : ((q*t:ℕ):ℝ) ≤ B := by
  have hp : 0 < X := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hb
  rw [Nat.cast_mul]
  refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul hq ht (by positivity) (by positivity)) 2)
    (le_trans ?_ hb')
  rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le, fwSplit]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [s.fit])

lemma FwSlack.cube (s : FwSlack θ σ α β δ) (hx : 1 ≤ X) (hf : F = X ^ δ)
    (hr : 1 ≤ R) (hr' : R ≤ X ^ θ) :
    ∃ J : ℝ, 1 ≤ J ∧ R = J ^ 3 ∧ F ^ 500 * J ^ 11 ≤ X ^ (1/2:ℝ) := by
  have hp : 0 < X := by linarith
  have hr₀ : 0 < R := by linarith
  let J := R ^ (1/3 : ℝ)
  have hj : 1 ≤ J := Real.one_le_rpow hr (by norm_num)
  have he : R = J ^ 3 := by
    unfold J
    rw [← Real.rpow_mul_natCast hr₀.le, show (1/3:ℝ)* (↑(3:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
  refine ⟨J,hj,he,?_⟩
  rw [hf, ← Real.rpow_mul_natCast hp.le]
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm (11:ℕ), pow_mul, ← he, ← Real.rpow_mul_natCast hp.le]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hr' 11) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [s.wide])


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
