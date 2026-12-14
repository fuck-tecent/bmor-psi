import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldGroup

/-! The modulus becomes smaller in the two Selberg transformations. The loss in the geometric estimate is paid for by the shorter frequency interval. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


variable {L R s d j X : ℕ} {Y T C Λ : ℝ}

def decrease (L d j : ℕ) := L.gcd d * j

theorem decrease_pos (hL : 0 < L) (d : ℕ) (hj : 0 < j) : 0 < decrease L d j :=
  Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hL) hj

theorem sing_mul (hj : j ∣ cut L d) : decrease L d j * sing L d j = L := by
  rw [decrease,mul_assoc,sing,Nat.mul_div_cancel' hj,cut,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem factor_scale (L d j : ℕ) : decrease L d j * factor L d j = (d*j)^2 := by
  have ha : L.gcd d * stride L d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  calc
    _ = L.gcd d * stride L d * d * j^2 := by unfold decrease factor; ring
    _ = _ := by rw [ha]; ring

theorem rejoin_lcm (L R s : ℕ) (hd : 0 < d) (hj : 0 < j) :
    R*s ≤ (L*s).gcd d * j * (R*moduli s d j) := by
  have he : s = (s.gcd d) * ((cut s d).gcd j) * moduli s d j := by
    rw [mul_assoc,moduli,show (cut s d).gcd j * cut (cut s d) j = cut s d from
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),cut,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  rw [mul_left_comm _ R]
  apply Nat.mul_le_mul_left
  refine he.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ (Nat.gcd_le_right _ hj)))
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd
    ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _))

theorem modulus_bound (R s L : ℕ) (hd : 0 < d) (hj : 0 < j) :
    R*s * d^2 ≤ (R*moduli s d j) * ((L*s).gcd d)^2 * factor L d j := by
  calc
    _ ≤ ((L*s).gcd d * j * (R*moduli s d j)) * (d * ((L*s).gcd d * stride L d)) :=
      Nat.mul_le_mul (rejoin_lcm L R s hd hj) (by rw [sq]; exact Nat.mul_le_mul_left _ (stride_scale L s hd))
    _ = _ := by unfold factor; ring

theorem modulus_div (R s L d j : ℕ) :
    R*s ∣ factor L d j * (R*moduli s d j) := by
  rw [mul_left_comm]
  apply mul_dvd_mul_left
  have h := (dvd_stride s d).trans (mul_dvd_mul_left _ (dvd_stride (cut s d) j))
  rw [← mul_assoc] at h
  refine h.trans (mul_dvd_mul_right ?_ _)
  exact mul_dvd_mul_right (dvd_mul_right _ _) _

theorem scaled_sq (hT : 0 < T) (hY : 0 < Y) (L d j : ℕ)
    (h : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C) :
    Real.sqrt (T / decrease L d j) * Real.sqrt (Y / factor L d j) =
      Real.sqrt R * (C / ((d*j:ℕ):ℝ)) := by
  rw [Real.sqrt_div hT.le,Real.sqrt_div hY.le,div_mul_div_comm,h,
    ← Real.sqrt_mul (Nat.cast_nonneg _),← Nat.cast_mul,factor_scale,Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _),mul_div_assoc]

theorem scaled_small (hR : 0 < R) (hs : 0 < s) (hd : 0 < d) (hj : 0 < j)
    (h : Y ≤ 100 * ((R*s:ℕ):ℝ)) :
    Y / factor L d j ≤ 100 * ((R*moduli s d j:ℕ):ℝ) := by
  have hF := factor_pos L hd hj
  have hm := Nat.le_of_dvd (Nat.mul_pos hF (Nat.mul_pos hR (moduli_pos hs d j)))
    (modulus_div R s L d j)
  rw [div_le_iff₀ (by positivity), mul_assoc,mul_comm _ (factor L d j:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by norm_num))

theorem scaled_l (hjd : j ∣ cut L d) (h : (L:ℝ)/T ≤ Λ) :
    (sing L d j:ℝ) / (T / decrease L d j) ≤ Λ := by
  rw [div_div_eq_mul_div, mul_comm, ← Nat.cast_mul,sing_mul hjd]
  exact h

private theorem root_loss {P p u v h D D' F : ℝ}
    (hP : 0 < P) (hp : 0 < p) (hF : 0 < F) (hD' : 0 ≤ D') (hv : 0 ≤ v)
    (hh : 0 ≤ h) (hvu : v ≤ u) (hpP : p ≤ P) (hcost : P ≤ p * h^2 * F)
    (hcard : D'*F ≤ D) :
    Real.sqrt D' * (1 + Real.sqrt (v / p)) ≤
      h * (Real.sqrt D * (1 + Real.sqrt (u / P))) := by
  have hd₀ : 0 ≤ D := (mul_nonneg hD' hF.le).trans hcard
  have h₀ : D' * P ≤ h^2 * D * p := by
    calc
      _ ≤ D' * (p*h^2*F) := by gcongr
      _ = h^2 * (D'*F) * p := by ring
      _ ≤ _ := by gcongr
  have h₁ : D' ≤ h^2 * D := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hpP hD').trans h₀) hp
  have h₂ : D' * (v/p) ≤ (h^2*D) * (u/P) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hp hP]
    calc
      _ = D' * P * v := by ring
      _ ≤ h^2 * D * p * u := by gcongr
      _ = _ := by ring
  rw [mul_add,mul_one,← mul_assoc h, mul_add _ 1, mul_one,
    ← Real.sqrt_mul hD', ← Real.sqrt_sq hh, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  exact add_le_add (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)

theorem cost_le {D D' E : ℝ} (H : ℕ) (hR : 0 < R) (hs : 0 < s) (hL : 0 < L)
    (hd : 0 < d) (hj : 0 < j) (hjd : j ∣ cut L d)
    (hT : 0 < T) (hE : 0 ≤ E) (hD' : 0 ≤ D') (hc : D' * factor L d j ≤ D) :
    cost R (moduli s d j) (sing L d j) H (T / decrease L d j) E Λ D' ≤
      loss L s d * cost R s L H T E Λ D := by
  have hp := Nat.mul_pos hR (moduli_pos hs d j)
  have hP := Nat.mul_pos hR hs
  have hF := factor_pos L hd hj
  have hl := decrease_pos hL d hj
  have htr : T / decrease L d j ≤ T := div_le_self hT.le (by exact_mod_cast hl)
  have hg : (sing L d j).gcd (R*moduli s d j) ≤ L.gcd (R*s) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hP)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (sing_dvd hjd))
        ((Nat.gcd_dvd_right _ _).trans (mul_dvd_mul_left _ (moduli_dvd s d j))))
  have hm : ((R*s:ℕ):ℝ) ≤ ((R*moduli s d j:ℕ):ℝ) * loss L s d ^ 2 * factor L d j := by
    rw [loss,div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast modulus_bound R s L hd hj
  have hi : (R*moduli s d j:ℕ) ≤ R*s :=
    Nat.le_of_dvd hP (mul_dvd_mul_left _ (moduli_dvd _ _ _))
  have hsqrt := root_loss (P:=((R*s:ℕ):ℝ)) (p:=((R*moduli s d j:ℕ):ℝ))
    (u:=Real.sqrt T * Real.sqrt (L.gcd (R*s)))
    (v:=Real.sqrt (T / decrease L d j) * Real.sqrt ((sing L d j).gcd (R*moduli s d j)))
    (by positivity) (by positivity) (by positivity) hD' (by positivity)
    (by unfold loss; positivity) (by gcongr) (by exact_mod_cast hi) hm hc
  unfold cost
  rw [mul_assoc _ (Real.sqrt D'), mul_assoc _ (Real.sqrt D), mul_left_comm (loss L s d)]
  exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

end TDAP.Fold
end
