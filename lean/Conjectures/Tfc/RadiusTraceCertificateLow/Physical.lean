import Mathlib
import Conjectures.Tfc.RadiusShellKernelBounds

noncomputable section
namespace TfcLowPhysical

def G (t b : ℝ) : ℝ := Real.log ((b+t)/(b-t))/(2*Real.pi*t*b)

private theorem aux (x X l l' t a m μ : ℝ) (hl : 0 ≤ l) (hl' : l ≤ l')
    (hx : l' ≤ x) (hX : 0 < X) (ha : 0 < a) (hat : a ≤ t) (ht : t < 1)
    (hm : μ ≤ m)
    (hp : t^3*x^5+(1-t^3)*l'^5 ≤ 35*μ)
    (he : 35*m ≤ a^3*X^5+(1-a^3)*l^5) : x ≤ X := by
  by_contra! hn
  have hu := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn hX.le (by decide : 5 ≠ 0)) (pow_pos ha 3)
  have hc : 0 ≤ 1-t^3 := sub_nonneg.mpr (pow_le_one₀ (ha.le.trans hat) ht.le)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 5) hc
  have hw := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hat 3))
    (sub_nonneg.mpr (pow_le_pow_left₀ hl (hl'.trans hx) 5))
  linarith only [hu,hv,hw,hp,he,hm]

private theorem eqG (t b : ℝ) (ht : t ≠ 0) : RadiusShell.g t b = G t b := by
  rw [RadiusShell.g, ite_eq_right ht, G, mul_right_comm (2*Real.pi) b t]

theorem bound (R β μ b t x y κ l m a c bM yl B C X Y kl kh : ℝ)
    (hl : l = (5:ℝ)^(1/4:ℝ)) (hR : 0 < R) (hμ : 0 < μ) (hm : μ ≤ m)
    (hB : 5 ≤ B) (hBβ : B ≤ β) (hβC : β ≤ C) (hb : 1 ≤ b) (hbM : b ≤ bM)
    (ht : 0 < t) (ht1 : t < 1) (ha : 0 ≤ a) (hat : a ≤ t) (htc : t ≤ c) (hc : c < 1)
    (hyl : 0 ≤ yl) (hylB : yl^4 ≤ B) (hlx : l ≤ x) (hry : β^(1/4:ℝ) ≤ y)
    (hxcap : x ≤ (391/200:ℝ)^2) (hycap : y ≤ (391/200:ℝ)^2)
    (hx : t^3*x^5+(1-t^3)*l^5 ≤ 35*μ)
    (hy : t^3*y^5+(1-t^3)*(β^(1/4:ℝ))^5 ≤ 35*μ)
    (hk : (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ)
    (hk' : κ ≤ Real.sqrt β*G t 1)
    (hX : 0 < X) (hY : 0 < Y)
    (hXb : (391/200:ℝ)^2 ≤ X ∨ 0 < a ∧ 35*m ≤ a^3*X^5+(1-a^3)*l^5)
    (hYb : (391/200:ℝ)^2 ≤ Y ∨ 0 < a ∧ 35*m ≤ a^3*Y^5+(1-a^3)*yl^5)
    (hkl : kl ≤ (B+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*
      (if a=0 then 1/(Real.pi*bM^2) else G a bM))
    (hkh : Real.sqrt C*G c 1 ≤ kh) :
    x ≤ X ∧ yl ≤ y ∧ y ≤ Y ∧ kl ≤ κ ∧ κ ≤ kh := by
  have hβ : 0 ≤ β := le_trans (by norm_num : (0:ℝ) ≤ 5) (hB.trans hBβ)
  have hβp : 0 ≤ β^(1/4:ℝ) := Real.rpow_nonneg hβ _
  have hylr : yl ≤ β^(1/4:ℝ) := by
    by_contra! h
    have heq : (β^(1/4:ℝ))^4 = β := by
      rw [← Real.rpow_mul_natCast hβ]
      norm_num
    have hp := pow_lt_pow_left₀ h hβp (by decide : 4 ≠ 0)
    exact (not_lt.mpr (hylB.trans hBβ)) (heq ▸ hp)
  have tl : t ∈ Set.Ico (0:ℝ) 1 := ⟨ht.le,ht1⟩
  have hbm := hb.trans hbM
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  refine ⟨?_, hylr.trans hry, ?_, hkl.trans (le_trans ?_ hk), hk'.trans (le_trans ?_ hkh)⟩
  · rcases hXb with h|⟨h1,h2⟩
    · exact hxcap.trans h
    · exact aux x X l l t a m μ hl0 le_rfl hlx hX h1 hat ht1 hm hx h2
  · rcases hYb with h|⟨h1,h2⟩
    · exact hycap.trans h
    · exact aux y Y yl (β^(1/4:ℝ)) t a m μ hyl hylr hry hY h1 hat ht1 hm hy h2
  · have ti : a ∈ Set.Ico (0:ℝ) 1 := ⟨ha,hat.trans_lt ht1⟩
    have ga : (if a=0 then 1/(Real.pi*bM^2) else G a bM) = RadiusShell.g a bM := by
      by_cases h : a = 0
      · simp [h,RadiusShell.g,one_div]
      · rw [ite_eq_right h,eqG _ _ h]
    rw [ga, ← eqG _ _ ht.ne']
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (add_le_add_left hBβ _) (by positivity)
    · exact (RadiusShell.g_mono bM hbm ti tl hat).trans (RadiusShell.g_anti t tl hb hbm hbM)
    · exact RadiusShell.g_nonneg a bM ti hbm
    · positivity
  · have ci : c ∈ Set.Ico (0:ℝ) 1 := ⟨ht.le.trans htc,hc⟩
    rw [← eqG _ _ ht.ne', ← eqG _ _ (ht.trans_le htc).ne']
    exact mul_le_mul (Real.sqrt_le_sqrt hβC) (RadiusShell.g_mono 1 le_rfl tl ci htc)
      (RadiusShell.g_nonneg t 1 tl le_rfl) (Real.sqrt_nonneg C)

end TfcLowPhysical
end
