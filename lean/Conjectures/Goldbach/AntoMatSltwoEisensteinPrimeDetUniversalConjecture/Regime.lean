import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Weyl
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Euler

/-!
# Scale hypotheses and the exponent from the inverse estimate
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis

structure Regime (f : Profile) (D X Y Q : ℕ) : Prop where
  dpos : 0 < D
  ypos : 0 < Y
  aspect : X = D*(Y*Y)
  height : ht (1:O) ≤ Y
  log_big : 100 ≤ Real.log X
  qpos : 1 ≤ Q
  small : 8 * (Q:ℝ) ≤ Y
  sf : f.scaleFactor ≤ Q
  mult : f.m ≤ Q
  sep : 2 * ((↑(Q*Q):ℝ))^3 < ((Y*Y:ℕ):ℝ)
  ln : 2*(Real.log X ^ 10)^8 ≤ (scale 81 X : ℝ)
  subarc : f.scaleFactor * scale 81 X ≤ Q
  spread : D * scale 81 X ≤ Q

variable {f : Profile} {D X Y Q : ℕ}

lemma Regime.yx (h : Regime f D X Y Q) : Y*Y ≤ X := by
  rw [h.aspect]
  exact Nat.le_mul_of_pos_left _ h.dpos

lemma Regime.xpos (h : Regime f D X Y Q) : 0 < X :=
  (mul_pos h.ypos h.ypos).trans_le h.yx

lemma Regime.base (h : Regime f D X Y Q) : scale 81 X ≤ Q :=
  (Nat.le_mul_of_pos_left _ h.dpos).trans h.spread

lemma Regime.largeness (h : Regime f D X Y Q) :
    81 ≤ Real.log X ^ 10 ∧ 8*(Real.log X ^ 10)^5 ≤ (Y:ℝ) := by
  have h₀ := h.log_big
  have h₁ : 1 ≤ Real.log X := by linarith
  have h₂ : 81 ≤ Real.log X^10 := by
    linarith [pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 10)]
  have h₃ := pow_le_pow_right₀ (by linarith : 1 ≤ Real.log X^10) (by decide : (5:ℕ) ≤ 8)
  have h₄ : (scale 81 X : ℝ) ≤ Q := by exact_mod_cast h.base
  exact ⟨h₂,by linarith [h.ln,h.small,pow_nonneg (by linarith : 0 ≤ Real.log X^10) 8]⟩

lemma decay_pow (d : ℕ) : (decay d)^32 = (d:ℝ) := by
  rw [decay,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma decay_scale {d : ℕ} (hd : 81^16 ≤ d) :
    81 ≤ (decay d)^2 ∧
    8*((decay d)^2)^5 ≤ 8*(d:ℝ) ∧ 2*((decay d)^2)^8 ≤ ((d-1:ℕ):ℝ) := by
  have he : ((decay d)^2)^16 = (d:ℝ) := by rw [← pow_mul];exact decay_pow d
  have h₀ : (81:ℝ)^16 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : 81 ≤ (decay d)^2 := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (sq_nonneg _) (by decide : (16:ℕ) ≠ 0)
    exact (not_lt_of_ge h₀) (he ▸ ht)
  have h₂ : 1 ≤ (decay d)^2 := by linarith
  have h₃ : 16 ≤ ((decay d)^2)^8 := by
    linarith [pow_le_pow_right₀ h₂ (by decide : (1:ℕ) ≤ 8)]
  refine ⟨h₁,?_,?_⟩
  · rw [← he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by decide)) (by norm_num)
  · rw [Nat.cast_sub (by omega),Nat.cast_one,← he,
      show (16:ℕ) = 8 * 2 by decide,pow_mul]
    nlinarith

end SLEis
end
