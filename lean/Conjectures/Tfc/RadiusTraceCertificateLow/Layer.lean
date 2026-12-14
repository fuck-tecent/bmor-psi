import Conjectures.Tfc.RadiusTraceCertificateLow.Tree
import Conjectures.Tfc.RadiusTraceCertificateLow.Fixed

namespace LowTree
open LowFixed
structure Slice where
  slab : CertBox.I
  t : Bounds
  b : BoxZ
  u : ℤ
  depth : ℕ
  code : ℕ
  i : ℕ
  j : ℕ

def valid (r : Row) (s : Slice) : Bool :=
  (replay r s.t s.u s.depth s.code s.b).1 &&
  decide (CertBox.poly CertBox.p₁ s.slab = (Q s.t.pl,Q s.t.ph))

theorem bound (r : Row) (s : Slice) (hr : rowOK r = true)
    (hd : 1/100 ≤ CertBox.D (vec r) (303/1000) 0)
    (hB : 0 ≤ Q r.B) (hl : 0 ≤ s.slab.1) (hp : valid r s = true)
    (R β t x y κ : ℝ) (hR : 0 < R) (hRr : R ≤ (rhi r:ℝ))
    (ht : CertBox.InI s.slab t)
    (hb : CertBox.InI (Q r.B,Q r.C) β)
    (hk : CertBox.InI (Q s.t.kl,Q s.t.kh) κ)
    (hs : CertBox.InB (box s.b) x y)
    (hx : 0 < x) (hy : 0 < y) (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4) :
    0 < CertBox.mR x y/R-197/1000 ∧
    CertBox.trace (vec r) R β (197/1000) (303/1000) 0 t x y κ ≤ (Q s.u : ℝ) := by
  obtain ⟨he,hpoly⟩ := Bool.and_eq_true_iff.mp hp
  have hp₁ := of_decide_eq_true hpoly
  obtain ⟨a,ha,hv⟩ := cover r s.t s.u s.depth s.code s.b x y hs he
  have hleaf := leaf_ok r s.t a s.u s.slab hr hp₁ hv
  have h := CertBox.leaf_sound (pos_R r)
    (by norm_num : (0:ℚ) ≤ 197/1000) (by norm_num : (0:ℚ) ≤ 303/1000)
    (by norm_num : (0:ℚ) ≤ 0) hB hl hd hleaf hR hRr ht hb hk ha hx hy hx4 hy4
  push_cast at h
  exact h
end LowTree
