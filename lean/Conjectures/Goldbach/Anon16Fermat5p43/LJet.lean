import Conjectures.Goldbach.Anon16Fermat5p43.LPoly
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

noncomputable section
namespace F543Real
private def Jet (t a b c : R) : Prop := ∃ z, a = b + t*(c+t*z)

private theorem Jet.add {t a b c d e f : R} (h : Jet t a b c) (k : Jet t d e f) :
    Jet t (a+d) (b+e) (c+f) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by ring⟩

private theorem Jet.mono (t x a : R) (n : ℕ) :
    Jet t ((t+x)^(n+1)*a) (x^(n+1)*a) ((n+1:R)*x^n*a) := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(t+x)*u+(n+1:R)*x^n*a,?_⟩
    rw [pow_succ (t+x),mul_comm _ (t+x),mul_assoc,hu,Nat.cast_succ]
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
theorem expansion (c t d : R) :
    ∃ z, Q (t-c*d) d = d^21 * Q (-c) 1 + t*(D c*d^20+t*z) := by
  have h0 : Jet t (Kap*d^21) (Kap*d^21) 0 := ⟨0,by ring⟩
  have h1 := (Jet.mono t (-c*d) (lam^20*d^20) 0).add h0
  have h2 := (Jet.mono t (-c*d) (20*lam^19*d^19) 1).add h1
  have h3 := (Jet.mono t (-c*d) (247*lam^18*d^18) 2).add h2
  have h4 := (Jet.mono t (-c*d) (2109*lam^17*d^17) 3).add h3
  have h5 := (Jet.mono t (-c*d) (13209*lam^16*d^16) 4).add h4
  have h6 := (Jet.mono t (-c*d) (62832*lam^15*d^15) 5).add h5
  have h7 := (Jet.mono t (-c*d) (231880*lam^14*d^14) 6).add h6
  have h8 := (Jet.mono t (-c*d) (672452*lam^13*d^13) 7).add h7
  have h9 := (Jet.mono t (-c*d) (1542684*lam^12*d^12) 8).add h8
  have h10 := (Jet.mono t (-c*d) (2804880*lam^11*d^11) 9).add h9
  have h11 := (Jet.mono t (-c*d) (4032015*lam^10*d^10) 10).add h10
  have h12 := (Jet.mono t (-c*d) (4552275*lam^9*d^9) 11).add h11
  have h13 := (Jet.mono t (-c*d) (3991995*lam^8*d^8) 12).add h12
  have h14 := (Jet.mono t (-c*d) (2674440*lam^7*d^7) 13).add h13
  have h15 := (Jet.mono t (-c*d) (1337220*lam^6*d^6) 14).add h14
  have h16 := (Jet.mono t (-c*d) (482885*lam^5*d^5) 15).add h15
  have h17 := (Jet.mono t (-c*d) (120175*lam^4*d^4) 16).add h16
  have h18 := (Jet.mono t (-c*d) (19228*lam^3*d^3) 17).add h17
  have h19 := (Jet.mono t (-c*d) (1771*lam^2*d^2) 18).add h18
  have h20 := (Jet.mono t (-c*d) (77*lam*d) 19).add h19
  have h21 := (Jet.mono t (-c*d) (1) 20).add h20

  obtain ⟨z,hz⟩ := h21
  refine ⟨z,?_⟩
  unfold Q D
  rw [sub_eq_add_neg,← neg_mul]
  generalize t + (-c*d) = u at hz ⊢
  linear_combination hz

theorem Q_factor {b d c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) (hb : IsCoprime b d) :
    ∃ z : R, Q b d = (b+c*d)*z ∧ IsCoprime (b+c*d) z := by
  let t := b+c*d
  obtain ⟨w,hw⟩ := expansion c t d
  refine ⟨D c*d^20+t*w,?_,?_⟩
  · simpa only [t,add_sub_cancel_right,hc.1,mul_zero,zero_add] using hw
  · have h1 : IsCoprime t d := hb.add_mul_right_left _
    have h2 : IsCoprime t (D c) := by
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hc.2
      exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,hv]⟩
    exact (h2.mul_right h1.pow_right).add_mul_left_right _

end F543Real
end
