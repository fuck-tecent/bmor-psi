import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Scaled
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Core

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37

private lemma baseLocal (a c C : ℤ) (hw : Even (a^2 + 7*c^2 + C)) (p : ℕ) (hp : p.Prime) :
    ∃ x z : ZMod p, x^2 + 7*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 7*((c:ZMod p)-z)^2 + C ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : (2 : ZMod p) = 0
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have he : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
    subst p
    refine ⟨1,0,by simp,?_⟩
    have hh := ZMod.intCast_eq_zero_iff_even.mpr hw
    push_cast at hh
    intro h
    apply (one_ne_zero : (1:ZMod 2) ≠ 0)
    linear_combination h - hh + (a:ZMod 2)*h2
  by_contra! h
  have hu := h 1 0 (by simp)
  have hv := h (-1) 0 (by simp)
  by_cases h7 : (7 : ZMod p) = 0
  · have h4 := h 2 0 (by simpa using pow_ne_zero 2 h2)
    have h6 : (6:ZMod p) = 0 := by linear_combination 2*h4 - 3*hu + hv
    exact (one_ne_zero : (1:ZMod p) ≠ 0) (by linear_combination h7 - h6)
  · have hu' := h 0 1 (by simpa using h7)
    have hv' := h 0 (-1) (by simpa using h7)
    have h8 : (1 : ZMod p) + 7 ≠ 0 := by
      intro he
      apply pow_ne_zero 3 h2
      linear_combination he
    have hpp := h 1 1 (by simpa using h8)
    have hmm := h (-1) (-1) (by simpa using h8)
    apply h2
    linear_combination hpp + hmm - hu' - hv'

private lemma oneAxisCRT (M : ℕ) (hM : M ≠ 0) (f : ∀ p : ℕ, ZMod p) :
    ∃ x : ℤ, ∀ p : ℕ, p.Prime → p ∣ M → (x : ZMod p) = f p := by
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset (fun p => (f p).val) id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr h)
  refine ⟨x, fun p hp hd => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (hx p (Nat.mem_primeFactors.mpr ⟨hp,hd,hM⟩))).trans (ZMod.natCast_zmod_val _)

theorem baseCRT (a c C : ℤ) (hw : Even (a^2 + 7*c^2 + C)) (M : ℕ) (hM : M ≠ 0) :
    ∃ x z : ℤ, M.Coprime (x^2+7*z^2).natAbs ∧ M.Coprime ((a-x)^2+7*(c-z)^2+C).natAbs := by
  classical
  have hloc (p : ℕ) : ∃ x z : ZMod p, p.Prime → x^2 + 7*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 7*((c:ZMod p)-z)^2 + C ≠ 0 := by
    by_cases hp : p.Prime
    · obtain ⟨x,z,h⟩ := baseLocal a c C hw p hp
      exact ⟨x,z,fun _ => h⟩
    · exact ⟨0,0,fun h => (hp h).elim⟩
  choose u v huv using hloc
  obtain ⟨x,hx⟩ := oneAxisCRT M hM u
  obtain ⟨z,hz⟩ := oneAxisCRT M hM v
  refine ⟨x,z,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (huv p hp).1 (by simpa [hx p hp hd, hz p hp hd] using he')
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (huv p hp).2 (by simpa [hx p hp hd, hz p hp hd] using he')

end Q37


-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37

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

end Q37

namespace Q37

theorem finishGeom (h : ∀ P : Q37.Params, Q37.Success P) : (
by
  classical
  exact
    let Q37 := QuaternionAlgebra ℤ (-3) 0 (-7)
    let isOddPrime35 : (Q37 → Prop) := fun q =>
      2 < q.re ^ 2 + 3 * q.imI ^ 2 + 7 * q.imJ ^ 2 + 21 * q.imK ^ 2 ∧
      (q.re ^ 2 + 3 * q.imI ^ 2 + 7 * q.imJ ^ 2 + 21 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q37,
      (∃ p q : Q37, isOddPrime35 p ∧ isOddPrime35 q ∧ p + q = w) ↔
      Even (w.re + w.imI + w.imJ + w.imK)
) := by
  dsimp only
  intro w
  have hs (x : ZMod 2) : x^2 = x := by revert x; decide
  have hm' : (3 : ZMod 2) = 1 := by decide
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hl := oddNorm 3 p.re p.imI p.imJ p.imK (by simpa [BigPrime,norm4] using hp)
    have hr := oddNorm 3 q.re q.imI q.imJ q.imK (by simpa [BigPrime,norm4] using hq)
    apply ZMod.intCast_eq_zero_iff_even.mp
    change ((((p.re + q.re) + (p.imI + q.imI) + (p.imJ + q.imJ) + (p.imK + q.imK) : ℤ) : ZMod 2)) = 0
    push_cast at hl hr ⊢
    simp only [hm', one_mul] at hl hr
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination hl + hr + hz
  · intro hw
    have h' : Even (w.re^2+7*w.imJ^2+(((3:ℕ):ℤ)*w.imI^2+7*(3:ℕ)*w.imK^2)) := by
      apply ZMod.intCast_eq_zero_iff_even.mp
      have he := ZMod.intCast_eq_zero_iff_even.mpr hw
      push_cast at he ⊢
      simp only [hs,hm',show (21:ZMod 2) = 1 by decide,show (7:ZMod 2) = 1 by decide,one_mul]
      linear_combination he
    obtain ⟨x,i,j,k,hp,hq⟩ := coords 3 (by decide) (by decide) w.re w.imI w.imJ w.imK h h'
    refine ⟨⟨x,i,j,k⟩,⟨w.re-x,w.imI-i,w.imJ-j,w.imK-k⟩,?_,?_,?_⟩
    · simpa [norm4,BigPrime] using hp
    · simpa [norm4,BigPrime] using hq
    · apply QuaternionAlgebra.ext <;> simp

end Q37
