import Conjectures.Tfc.RadiusTraceCertificateLow.FixedGeom
import Conjectures.Tfc.RadiusTraceCertificateLow.CapsDefs

namespace LowCaps
open LowFixed

lemma qpow {a : ℝ} (ha : 0 ≤ a) : (a^(1/4:ℝ))^4 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

lemma xmin_le : (xmin:ℝ) ≤ (5:ℝ)^(1/4:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num [xmin]) (by positivity)
    (by decide : 4 ≠ 0)).mp
  rw [qpow (by norm_num : (0:ℝ) ≤ 5)]
  norm_num [xmin]

lemma lower_coef (B : ℝ) (hB : 5 ≤ B) :
    (B+132287565/10000000)/(81521478/10000000) ≤
    (B+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35) := by
  have h1 : 132287565/10000000 ≤ Real.sqrt 5*Real.sqrt 35 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h2 : Real.sqrt 5+Real.sqrt 35 ≤ 81521478/10000000 := by
    have p : Real.sqrt 5 ≤ 22360680/10000000 := Real.sqrt_le_iff.mpr (by norm_num)
    have q : Real.sqrt 35 ≤ 59160798/10000000 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [p,q]
  exact (div_le_div_of_nonneg_left (by linarith : 0 ≤ B+132287565/10000000)
      (by positivity) h2).trans
    (div_le_div_of_nonneg_right (add_le_add_right h1 _) (by positivity))

lemma b_cap {R β μ b yl M₀ cap : ℝ} (hr0 : 0 < R) (hβ : 5 ≤ β)
    (hμ : 0 < μ) (hm : μ ≤ M₀) (hbμ : β ≤ μ^4)
    (hb : 1 ≤ b) (hr : b*R ≤ 917/1000)
    (hb3 : b^3 ≤ 1+(μ-β^(1/4:ℝ))/(5^(1/4:ℝ)))
    (hy : 0 ≤ yl) (hy4 : yl^4 ≤ β) (hc : 1 ≤ cap)
    (h : (4/5 < R ∧ 917/800 ≤ cap) ∨ 1+(M₀-yl)/(xmin:ℝ) ≤ cap^3) : b ≤ cap := by
  have hb0 : 0 ≤ b := by linarith
  rcases h with h|h
  · have he := mul_le_mul_of_nonneg_left h.1.le hb0
    linarith only [h.2,hr,he]
  · have hb0' : 0 ≤ β := by linarith
    have hrt : 0 ≤ β^(1/4:ℝ) := Real.rpow_nonneg hb0' _
    have hl : yl ≤ β^(1/4:ℝ) := by
      apply (pow_le_pow_iff_left₀ hy hrt (by decide : 4 ≠ 0)).mp
      rwa [qpow hb0']
    have hu : β^(1/4:ℝ) ≤ μ := by
      apply (pow_le_pow_iff_left₀ hrt hμ.le (by decide : 4 ≠ 0)).mp
      rwa [qpow hb0']
    have he : 0 < (xmin:ℝ) := by norm_num [xmin]
    have hd := (div_le_div_of_nonneg_left (sub_nonneg.mpr hu) he xmin_le).trans
      (div_le_div_of_nonneg_right (sub_le_sub hm hl) he.le)
    apply (pow_le_pow_iff_left₀ hb0 (by linarith : 0 ≤ cap) (by decide : 3 ≠ 0)).mp
    exact (hb3.trans (by gcongr)).trans h


theorem bounds (r : Row) (p : Caps) (h : ok r p = true) (R β μ b : ℝ)
    (hR : (rlo r : ℝ) < R) (_hR' : R ≤ (rhi r:ℝ))
    (hβ : 5 ≤ β) (hBβ : (Q r.B:ℝ) ≤ β) (_hβC : β ≤ (Q r.C:ℝ))
    (hμ : 0 < μ) (hm : μ ≤ (M:ℝ)) (hbμ : β ≤ μ^4)
    (hb : 1 ≤ b) (hr : b*R ≤ 917/1000)
    (hb3 : b^3 ≤ 1+(μ-β^(1/4:ℝ))/(5^(1/4:ℝ))) :
    5 ≤ (Q r.B:ℝ) ∧ b ≤ (p.bM:ℝ) ∧ 0 ≤ (p.yl:ℝ) ∧ (p.yl:ℝ)^4 ≤ (Q r.B:ℝ) ∧
    (p.L:ℝ) ≤ ((Q r.B:ℝ)+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35) ∧
    Real.sqrt (Q r.C:ℝ) ≤ (p.H:ℝ) ∧ 1 ≤ p.bM ∧ 0 ≤ p.L ∧ 0 ≤ p.H ∧
    rowOK r = true ∧ 1/100 ≤ CertBox.D (vec r) (303/1000) 0 := by
  unfold ok at h
  obtain ⟨hB,hy,hy4,hL,hH,hc,hbM,hL0,hH0,hrow,hD⟩ := of_decide_eq_true h
  have hBr : 5 ≤ (Q r.B:ℝ) := by exact_mod_cast hB
  have hyr : 0 ≤ (p.yl:ℝ) := by exact_mod_cast hy
  have hy4r : (p.yl:ℝ)^4 ≤ (Q r.B:ℝ) := by exact_mod_cast hy4
  have hr0 : 0 < R := (Rat.cast_nonneg.mpr (range_R r).1).trans_lt hR
  have hcr : (4/5 < R ∧ 917/800 ≤ (p.bM:ℝ)) ∨ 1+((M:ℝ)-p.yl)/(xmin:ℝ) ≤ (p.bM:ℝ)^3 := by
    rcases hc with h|h
    · have hh := (Rat.cast_le (K := ℝ)).mpr h.2
      push_cast at hh
      simp only [rlo,h.1,Bool.false_eq_true,ite_false] at hR
      push_cast at hR
      exact Or.inl ⟨hR,hh⟩
    · exact Or.inr (by exact_mod_cast h)
  have he := b_cap hr0 hβ hμ hm hbμ hb hr hb3 hyr (hy4r.trans hBβ)
    (by exact_mod_cast hbM : 1 ≤ (p.bM:ℝ)) hcr
  refine ⟨hBr,he,hyr,hy4r,?_,?_,hbM,hL0,hH0,hrow,hD⟩
  · apply le_trans _ (lower_coef _ hBr)
    have hh := (Rat.cast_le (K := ℝ)).mpr hL
    push_cast at hh
    exact hh
  · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hH0, by exact_mod_cast hH⟩

end LowCaps
