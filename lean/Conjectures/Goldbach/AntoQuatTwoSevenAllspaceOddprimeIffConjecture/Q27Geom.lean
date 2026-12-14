import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Scaled
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Local

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Geom.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27

def norm4 (m a b c d : ℤ) : ℤ := a^2+m*b^2+7*c^2+7*m*d^2

private def R0 (m a b c d x U V Z T : ℤ) := x + a*T - m*b*U - 7*c*V - 7*m*d*Z
private def R1 (a b c d U V Z T : ℤ) := b*T + a*U - 7*d*V + 7*c*Z
private def R2 (m a b c d z U V Z T : ℤ) := z + c*T + m*d*U + a*V - m*b*Z
private def R3 (a b c d U V Z T : ℤ) := d*T - c*U + b*V + a*Z

set_option maxHeartbeats 1600000 in
private lemma normPair (m a b c d x z U V Z T : ℤ) :
    let X := R0 m a b c d x U V Z T
    let Y := R1 a b c d U V Z T
    let J := R2 m a b c d z U V Z T
    let K := R3 a b c d U V Z T
    let E := effect m (norm4 m a b c d) (m*(7*z*d-x*b)) (x*a+7*z*c)
      (7*(z*a-x*c)) (-7*m*(x*d+z*b)) U V Z T
    norm4 m X Y J K = x^2+7*z^2 + E ∧
    norm4 m (a-X) (b-Y) (c-J) (d-K) =
      ((a-x)^2+7*(c-z)^2+(m*b^2+7*m*d^2)) + E - 2*norm4 m a b c d*T := by
  dsimp only [R0,R1,R2,R3,norm4,effect]
  constructor <;> ring

private lemma getMod (A B : ℕ) (hA : 0 < A) :
    ∃ M : ℕ, 0 < M ∧ A ∣ M ∧ 24 ∣ M ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
  refine ⟨24*A*B.factorial, Nat.mul_pos (Nat.mul_pos (by decide) hA)
    (Nat.factorial_pos B), dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
  exact fun p hp h => dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _

theorem coords (m : ℕ) (hm : 0 < m) (hm' : m ≤ 3) (a b c d : ℤ)
    (h : ∀ P : Params, Success P)
    (hw : Even (a^2 + 7*c^2 + ((m:ℤ)*b^2+7*m*d^2))) :
    ∃ x i j k : ℤ, BigPrime (norm4 m x i j k) ∧ BigPrime (norm4 m (a-x) (b-i) (c-j) (d-k)) := by
  by_cases ha : 0 < norm4 m a b c d
  · let A := (norm4 m a b c d).toNat
    have hA : 0 < A := by omega
    have ha' : (A : ℤ) = norm4 m a b c d := Int.toNat_of_nonneg ha.le
    obtain ⟨M,hM,hAM,h24,hsm⟩ := getMod A (10^12) hA
    obtain ⟨x,z,hx,hy⟩ := baseCRT a c ((m:ℤ)*b^2+7*m*d^2) hw M hM.ne'
    obtain ⟨U,V,Z,T,hl,hr⟩ := scaledLift m A M hm hm' hA hM hAM h24 hsm _ _
      (m*(7*z*d-x*b)) (x*a+7*z*c) (7*(z*a-x*c)) (-7*(m:ℤ)*(x*d+z*b)) hx hy h
    rw [ha'] at hl hr
    refine ⟨R0 m a b c d x U V Z T, R1 a b c d U V Z T, R2 m a b c d z U V Z T,
      R3 a b c d U V Z T, ?_, ?_⟩
    · rw [(normPair m a b c d x z U V Z T).1]
      exact hl
    · rw [(normPair m a b c d x z U V Z T).2]
      exact hr
  · have hz : a^2 = 0 ∧ b^2 = 0 ∧ c^2 = 0 ∧ d^2 = 0 := by
      have ma : (1:ℤ) ≤ m := by omega
      have mb := mul_le_mul_of_nonneg_right ma (sq_nonneg b)
      have md := mul_le_mul_of_nonneg_right ma (sq_nonneg d)
      unfold norm4 at ha
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
    simp only [sq_eq_zero_iff] at hz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hz
    refine ⟨0,0,1,0,?_,?_⟩ <;> norm_num [BigPrime,norm4]

theorem oddNorm (m a b c d : ℤ) (h : BigPrime (norm4 m a b c d)) :
    ((a + m*b + c + m*d : ℤ) : ZMod 2) = 1 := by
  have hs (x : ZMod 2) : x^2 = x := by revert x; decide
  have hn : (norm4 m a b c d : ZMod 2) ≠ 0 := by
    intro e
    have hd : 2 ∣ (norm4 m a b c d).natAbs := Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h.2).mp hd
    have := h.1
    omega
  unfold norm4 at hn
  push_cast at hn ⊢
  simp only [hs, show (7 : ZMod 2) = 1 by decide, one_mul] at hn
  have ho : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact ho _ hn

end Q27

namespace Q27

theorem finishGeom (h : ∀ P : Q27.Params, Q27.Success P) : (
by
  classical
  exact
    let Q27 := QuaternionAlgebra ℤ (-2) 0 (-7)
    let isOddPrime27 : (Q27 → Prop) := fun q =>
      2 < q.re ^ 2 + 2 * q.imI ^ 2 + 7 * q.imJ ^ 2 + 14 * q.imK ^ 2 ∧
      (q.re ^ 2 + 2 * q.imI ^ 2 + 7 * q.imJ ^ 2 + 14 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q27,
      (∃ p q : Q27, isOddPrime27 p ∧ isOddPrime27 q ∧ p + q = w) ↔
      Even (w.re + w.imJ)
) := by
  dsimp only
  intro w
  have hs (x : ZMod 2) : x^2 = x := by revert x; decide
  have hm' : (2 : ZMod 2) = 0 := by decide
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hl := oddNorm 2 p.re p.imI p.imJ p.imK (by simpa [BigPrime,norm4] using hp)
    have hr := oddNorm 2 q.re q.imI q.imJ q.imK (by simpa [BigPrime,norm4] using hq)
    apply ZMod.intCast_eq_zero_iff_even.mp
    change ((((p.re + q.re) + (p.imJ + q.imJ) : ℤ) : ZMod 2)) = 0
    push_cast at hl hr ⊢
    simp only [hm', zero_mul, add_zero] at hl hr
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination hl + hr + hz
  · intro hw
    have h' : Even (w.re^2+7*w.imJ^2+(((2:ℕ):ℤ)*w.imI^2+7*(2:ℕ)*w.imK^2)) := by
      apply ZMod.intCast_eq_zero_iff_even.mp
      have he := ZMod.intCast_eq_zero_iff_even.mpr hw
      push_cast at he ⊢
      simp only [hs,hm',show (14:ZMod 2) = 0 by decide,show (7:ZMod 2) = 1 by decide,one_mul,zero_mul,add_zero]
      linear_combination he
    obtain ⟨x,i,j,k,hp,hq⟩ := coords 2 (by decide) (by decide) w.re w.imI w.imJ w.imK h h'
    refine ⟨⟨x,i,j,k⟩,⟨w.re-x,w.imI-i,w.imJ-j,w.imK-k⟩,?_,?_,?_⟩
    · simpa [norm4,BigPrime] using hp
    · simpa [norm4,BigPrime] using hq
    · apply QuaternionAlgebra.ext <;> simp

end Q27
