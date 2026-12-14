import Conjectures.Tfc.RadiusTraceCertificateLow.Gate
import Conjectures.Tfc.RadiusTraceCertificateLow.Caps

noncomputable section
namespace LowMain
open LowFixed LowTree LowCaps

def physical (R β μ b : ℝ) (x y κ : ℝ → ℝ) :=
  1 ≤ b ∧ b*R ≤ 917/1000 ∧ b^3 ≤ 1+(μ-β^(1/4 : ℝ))/ell ∧
  Measurable x ∧ Measurable y ∧ Measurable κ ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ell ≤ x t ∧ β^(1/4 : ℝ) ≤ y t ∧ x t ≤ (391/200 : ℝ)^2 ∧ y t ≤ (391/200 : ℝ)^2 ∧
    t^3*(x t)^5+(1-t^3)*ell^5 ≤ 35*μ ∧
    t^3*(y t)^5+(1-t^3)*(β^(1/4 : ℝ))^5 ≤ 35*μ ∧
    (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*TfcLowPhysical.G t b ≤ κ t ∧
    κ t ≤ Real.sqrt β*TfcLowPhysical.G t 1

def density (z : CertBox.M) (R β : ℝ) (x y κ : ℝ → ℝ) (t : ℝ) :=
  t^2*CertBox.trace z R β (197/1000) (303/1000) 0 t (x t) (y t) (κ t)

set_option maxHeartbeats 1200000 in
theorem point (r : Row) (p : Caps) (s : Slice) (hrow : ok r p = true)
    (hv : valid r s = true) (hg : gate p s = true)
    (R β μ b : ℝ) (x y κ : ℝ → ℝ) (hR : (rlo r:ℝ) < R) (hR' : R ≤ (rhi r:ℝ))
    (hβ : 5 ≤ β) (hBβ : (Q r.B:ℝ) ≤ β) (hβC : β ≤ (Q r.C:ℝ))
    (hμ : 0 < μ) (hm : μ ≤ (M:ℝ)) (hbμ : β ≤ μ^4)
    (hp : physical R β μ b x y κ)
    (t : ℝ) (ht : t ∈ Set.Ioo (s.slab.1:ℝ) (s.slab.2:ℝ)) :
    density (vec r) R β x y κ t ≤ (Q s.u:ℝ)*t^2 := by
  obtain ⟨hb,hbr,hb3,_,_,_,hph⟩ := hp
  obtain ⟨hB,hbm,hyl,hyl4,hL,hH,hbm',hL',hH',hro,hD⟩ :=
    LowCaps.bounds r p hrow R β μ b hR hR' hβ hBβ hβC hμ hm hbμ hb hbr hb3
  obtain ⟨hdata,hgate⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨ha,hac,hc,hx0,hy0,hX,hY,hxp,hyp⟩ := of_decide_eq_true hdata
  have ha' : 0 ≤ (s.slab.1:ℝ) := by exact_mod_cast ha
  have hc' : (s.slab.2:ℝ) < 1 := by exact_mod_cast hc
  have ht0 := ha'.trans_lt ht.1
  have ht1 := ht.2.trans hc'
  obtain ⟨hlx,hry,hxc,hyc,hx5,hy5,hkl,hkh⟩ := hph t ⟨ht0,ht1⟩
  obtain ⟨hkl',hkh'⟩ := LowKernel.kBounds _ _ _ _ _ _ _ _ _ ha hac hc hbm' hL' hH' hgate
  have hkL := hkl'.trans (mul_le_mul_of_nonneg_right hL
    (kernel_zero _ _ ha' (ht.1.trans ht1) (hb.trans hbm)))
  have hg0 : 0 ≤ TfcLowPhysical.G (s.slab.2:ℝ) 1 := by
    have hcp := ht0.trans ht.2
    have hz := kernel_zero _ _ hcp.le hc' le_rfl
    rwa [if_neg hcp.ne'] at hz
  have hkH := (mul_le_mul_of_nonneg_right hH hg0).trans hkh'
  have hX' := upper_real _ _ _ ell (hac.trans hc) (by norm_num [xmin]) xmin_le hxp
  have hY' := upper_real _ _ _ (p.yl:ℝ) (hac.trans hc) (by exact_mod_cast hyl) le_rfl hyp
  have hR0 : 0 < R := (Rat.cast_nonneg.mpr (range_R r).1).trans_lt hR
  obtain ⟨hx,hy,hy',hk,hk'⟩ := TfcLowPhysical.bound R β μ b t (x t) (y t) (κ t)
    ell M s.slab.1 s.slab.2 p.bM p.yl (Q r.B) (Q r.C) (Q s.b.1.2) (Q s.b.2.2)
    (Q s.t.kl) (Q s.t.kh) rfl hR0 hμ hm hB hBβ hβC hb hbm ht0 ht1 ha' ht.1.le ht.2.le hc'
    hyl hyl4 hlx hry hxc hyc hx5 hy5 hkl hkh (by exact_mod_cast hX) (by exact_mod_cast hY)
    hX' hY' hkL hkH
  have hs : CertBox.InB (box s.b) (x t) (y t) := by
    change ((Q s.b.1.1:ℝ) ≤ x t ∧ _) ∧ ((Q s.b.2.1:ℝ) ≤ y t ∧ _)
    rw [hx0,hy0]
    exact ⟨⟨xmin_le.trans hlx,hx⟩,hy,hy'⟩
  have hly : ell ≤ y t :=
    (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 5) hβ (by norm_num : (0:ℝ) ≤ 1/4)).trans hry
  have hf (z : ℝ) (h : ell ≤ z) : 5 ≤ z^4 := ell_four ▸ pow_le_pow_left₀ ell_pos.le h 4
  have hBq : 0 ≤ Q r.B := by exact_mod_cast (by linarith : (0:ℝ) ≤ (Q r.B:ℝ))
  have he := LowTree.bound r s hro hD hBq ha hv R β t (x t) (y t) (κ t) hR0 hR'
    ⟨ht.1.le,ht.2.le⟩ ⟨hBβ,hβC⟩ ⟨hk,hk'⟩ hs (ell_pos.trans_le hlx) (ell_pos.trans_le hly)
    (hf _ hlx) (hf _ hly)
  unfold density
  rw [mul_comm (Q s.u:ℝ)]
  exact mul_le_mul_of_nonneg_left he.2 (sq_nonneg t)
end LowMain
end
