import Conjectures.Tfc.RadiusTraceCertificateLow.FixedChannels

namespace LowFixed
open CertBox

def upper (r : Row) (p q k i j : I) : ℚ :=
  303/1000*(V1 r p i j)^2 + 0*(V2 r q i j)^2 +
  (V0 r p q k i j)^2/D (vec r) (303/1000) 0

set_option maxHeartbeats 1200000 in
theorem leaf_ok (r : Row) (t : Bounds) (b : BoxZ) (U : ℤ) (slab : I)
    (hr : rowOK r = true)
    (hp : poly p₁ slab = (Q t.pl,Q t.ph))
    (he : check r t b U = true) :
    leaf (box b) (Q r.B,Q r.C) (Q t.kl,Q t.kh) slab (rhi r) (197/1000)
      (303/1000) 0 (Q U) (vec r) = true := by
  unfold check at he
  unfold rowOK at hr
  obtain ⟨hx,hxu,hy,hyv,hd,hnum⟩ := of_decide_eq_true he
  obtain ⟨hD,hv,hw,hf,hg,hA,hJ⟩ := of_decide_eq_true hr
  have hu := lt_of_lt_of_le hx hxu
  have hz := lt_of_lt_of_le hy hyv
  have hd' : 0 < divisor r b := by
    unfold divisor S
    positivity
  have e : CertBox.den (box b) (rhi r) (197/1000) = Q (den r b) := den_eq r b hu hz
  apply decide_eq_true
  change 0 < Q b.1.1 ∧ Q b.1.1 ≤ Q b.1.2 ∧ 0 < Q b.2.1 ∧ Q b.2.1 ≤ Q b.2.2 ∧
    0 < CertBox.den (box b) (rhi r) (197/1000) ∧
    up (upper r (poly p₁ slab) (poly p₂ slab) (Q t.kl,Q t.kh) (ai (box b))
      (ji (box b) (Q r.B,Q r.C)) / CertBox.den (box b) (rhi r) (197/1000)) ≤ Q U
  rw [e, hp, ai_eq b hx hy hu hz, ji_eq b r hx hy hu hz]
  refine ⟨Q_pos hx, Q_le hxu, Q_pos hy, Q_le hyv, Q_pos hd, ?_⟩
  apply up_from_ratio _ _ _ U hd' _ hnum
  unfold upper
  rw [V1_eq r t b hv hf, zero_mul, add_zero, V0_eq r t b _ hv hA hJ, delta_eq]
  exact scaled_total _ _ _ _ hd hD

end LowFixed
