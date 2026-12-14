import Main
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture

/-
Adaptation for the form (1, 1, 3, 3). Apache-2.0.
ji-jia and the Goldbach community, Q17Geom and the analytic assembly in
AgocQuatOneSevenAllspaceOddprimeIffConjecture at 88deac7771f2f949f7dfaf6c5e5bd419360c4897.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/88deac7771f2f949f7dfaf6c5e5bd419360c4897/lean/Conjectures/Goldbach/AgocQuatOneSevenAllspaceOddprimeIffConjecture
Earlier work by bowenzhu433-tech (712a92994), alexivy and the community (7e36bd867).
Here the quaternion lift, its norm identity, local coprimality and the origin
case use coefficient three. The analytic result about Params is unchanged.
-/

namespace Q13Lift
open Q17

private lemma localOffset (C v : ℤ) (hC : ¬ Even C) (p : ℕ) (hp : Nat.Prime p) :
    ∃ t : ZMod p, 1 + t^2 ≠ 0 ∧ (C : ZMod p) + t^2 - 2 * v * t ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hz : (C : ZMod p) = 0
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro e
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
      have he : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
      subst p
      exact hC (ZMod.intCast_eq_zero_iff_even.mp hz)
    by_cases hv : (1 : ZMod p) - 2 * v = 0
    · refine ⟨-1, by simpa [one_add_one_eq_two] using h2, ?_⟩
      intro h
      apply h2
      linear_combination hv + h - hz
    · exact ⟨1, by simpa [one_add_one_eq_two] using h2, by simpa [hz] using hv⟩
  · exact ⟨0, by simp, by simpa using hz⟩

private lemma offsetCRT (C v : ℤ) (hC : ¬ Even C) (M : ℕ) (hM : M ≠ 0) :
    ∃ y : ℤ, Nat.Coprime M (1 + y^2).natAbs ∧ Nat.Coprime M (C + y^2 - 2 * v * y).natAbs := by
  classical
  have hloc (p : ℕ) : ∃ t : ZMod p, p.Prime →
      1 + t^2 ≠ 0 ∧ (C : ZMod p) + t^2 - 2 * v * t ≠ 0 := by
    by_cases hp : Nat.Prime p
    · obtain ⟨t,ht⟩ := localOffset C v hC p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using hloc
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset (fun p => (t p).val) id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr h)
  have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : (y : ZMod p) = t p := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hy p (Nat.mem_primeFactors.mpr ⟨hp,hd,hM⟩))).trans (ZMod.natCast_zmod_val _)
  refine ⟨y, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (ht p hp).1 (by simpa [hs p hp hd] using he')
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (ht p hp).2 (by simpa [hs p hp hd] using he')

end Q13Lift

namespace Q13Lift
open Q17

private lemma oddBase (a b c d : ℤ) (h : Even (a+b+c+d)) :
    ¬ Even ((a-1)^2+b^2+3*c^2+3*d^2) := by
  have hs (x : ZMod 2) : x^2 = x := by revert x; decide
  intro e
  have he := ZMod.intCast_eq_zero_iff_even.mpr e
  have hh := ZMod.intCast_eq_zero_iff_even.mpr h
  push_cast at he hh
  simp only [hs, show (3 : ZMod 2) = 1 by decide, one_mul] at he
  have : (1 : ZMod 2) = 0 := by linear_combination hh - he
  exact one_ne_zero this

end Q13Lift

namespace Q13Lift
open Q17

private lemma auxUnit (M : ℕ) (x : ℤ) :
    Nat.Coprime M x.natAbs ↔ ∀ p : ℕ, p.Prime → p ∣ M → (x : ZMod p) ≠ 0 := by
  constructor
  · intro h p hp hd he
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
      (Int.natCast_dvd_natCast.mp
        (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)))) h
  · intro h
    exact Nat.coprime_of_dvd fun p hp hd he =>
      h p hp hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he)))

private lemma shiftLocal (p : ℕ) (hp : p.Prime) (a b c d e : ZMod p)
    (ha : a ≠ 0) (h24 : (24 : ZMod p) ≠ 0) :
    ∃ t : ZMod p, c + b*t + a*t^2 ≠ 0 ∧ e + d*t + a*t^2 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have zero (t : ZMod p) : (c + b*t + a*t^2) * (e + d*t + a*t^2) = 0 := by
    by_cases hh : c + b*t + a*t^2 = 0
    · exact mul_eq_zero.mpr (.inl hh)
    · exact mul_eq_zero.mpr (.inr (h t hh))
  have hzero : (24 : ZMod p) * a^2 = 0 := by
    linear_combination zero 4 - 4 * zero 3 + 6 * zero 2 - 4 * zero 1 + zero 0
  exact mul_ne_zero h24 (pow_ne_zero _ ha) hzero

private lemma shiftCRT (A b c d e : ℤ) (M E : ℕ) (hM : M ≠ 0) (hE : E ≠ 0)
    (hA : A.natAbs ∣ M) (h24 : 24 ∣ M)
    (hc : Nat.Coprime M c.natAbs) (he : Nat.Coprime M e.natAbs) :
    ∃ t : ℤ, Nat.Coprime (M*E) (c + b*t + A*t^2).natAbs ∧
      Nat.Coprime (M*E) (e + d*t + A*t^2).natAbs := by
  classical
  have hloc (p : ℕ) : ∃ t : ZMod p, p.Prime →
      (c : ZMod p) + b*t + A*t^2 ≠ 0 ∧ (e : ZMod p) + d*t + A*t^2 ≠ 0 := by
    by_cases hp : Nat.Prime p
    · by_cases hd : p ∣ M
      · refine ⟨0, fun _ => ?_⟩
        simpa using (And.intro ((auxUnit _ _).mp hc p hp hd) ((auxUnit _ _).mp he p hp hd))
      have ha : (A : ZMod p) ≠ 0 := by
        intro hz
        exact hd (dvd_trans (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))) hA)
      have hx : (24 : ZMod p) ≠ 0 := by
        intro hz
        exact hd (dvd_trans ((ZMod.natCast_eq_zero_iff 24 p).mp (by simpa using hz)) h24)
      obtain ⟨t, ht⟩ := shiftLocal p hp A b c d e ha hx
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using hloc
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset (fun p => (t p).val) id (M*E).primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr h)
  have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ M*E) : (y : ZMod p) = t p := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hy p (Nat.mem_primeFactors.mpr ⟨hp,hd,mul_ne_zero hM hE⟩))).trans
        (ZMod.natCast_zmod_val _)
  refine ⟨y, (auxUnit _ _).mpr ?_, (auxUnit _ _).mpr ?_⟩
  · intro p hp hd
    simpa [hs p hp hd] using (ht p hp).1
  · intro p hp hd
    simpa [hs p hp hd] using (ht p hp).2

end Q13Lift

namespace Q13Lift
open Q17

private def norm4 (a b c d : ℤ) : ℤ := a^2+b^2+3*c^2+3*d^2

private def R0 (a b c d U V' Z T : ℤ) := 1 + a*T - b*U - 3*c*V' - 3*d*Z
private def R1 (a b c d y U V' Z T : ℤ) := y + b*T + a*U - 3*d*V' + 3*c*Z
private def R2 (a b c d U V' Z T : ℤ) := c*T + d*U + a*V' - b*Z
private def R3 (a b c d U V' Z T : ℤ) := d*T - c*U + b*V' + a*Z

private def E (a b c d y U V' Z T : ℤ) : ℤ :=
    2*(a*y-b)*U + 2*(-3*(c+y*d))*V' + 2*(3*(y*c-d))*Z + 2*(a+b*y)*T +
    norm4 a b c d * (U^2+3*V'^2+3*Z^2+T^2)

private lemma normPair (a b c d y U V' Z T : ℤ) :
    let x := R0 a b c d U V' Z T
    let i := R1 a b c d y U V' Z T
    let j := R2 a b c d U V' Z T
    let k := R3 a b c d U V' Z T
    norm4 x i j k = 1+y^2 + E a b c d y U V' Z T ∧
    norm4 (a-x) (b-i) (c-j) (d-k) =
      norm4 (a-1) b c d + y^2-2*b*y + E a b c d y U V' Z T - 2*norm4 a b c d*T := by
  dsimp only [R0,R1,R2,R3,norm4,E]
  constructor <;> ring

private def makeParams (A C R : ℕ) (c c' b₂ b₃ bt : ℤ)
    (hA : 0 < A) (hC : 0 < C) (hR : 0 < R)
    (hs : ∀ p : ℕ, p.Prime → p ≤ 10^12 → p ∣ R)
    (hAR : A ∣ R) (hCR : C ∣ R)
    (hc : R.Coprime c.natAbs) (hc' : R.Coprime c'.natAbs) : Params :=
  let D := 4 * C^2 * R
  have hD (p : ℕ) (hp : p.Prime) (h : p ∣ D) : p ∣ R := by
    rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact hs p hp ((Nat.le_of_dvd (by decide : 0 < 4) h).trans (by decide))
      · exact dvd_trans (hp.dvd_of_dvd_pow h) hCR
    · exact h
  have cop (x : ℕ) (hx : R.Coprime x) : D.Coprime x := by
    apply Nat.coprime_of_dvd
    intro p hp hd he
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hD p hp hd) he) hx
  { D := D
    A := A
    a := R*A
    b := 3*R*A*C^2
    d := R*A*C^2
    c := c
    c' := c'
    b₂ := b₂
    b₃ := b₃
    bt := bt
    hD := by dsimp [D]; positivity
    hA := hA
    ha := by positivity
    hb := by positivity
    hd := by positivity
    hcop := cop _ hc
    hcop' := cop _ hc'
    hsmall := fun p hp h => dvd_mul_of_dvd_right (hs p hp h) _
    hbad := fun p hp h => dvd_mul_of_dvd_left (hD p hp h) _
    hsupp := by
      intro p hp h
      apply dvd_mul_of_dvd_right
      simp only [hp.dvd_mul] at h
      rcases h with (((h | h) | (((h | h) | h) | h)) | h)
      · exact h
      · exact dvd_trans h hAR
      · exact hs p hp ((Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide))
      · exact h
      · exact dvd_trans h hAR
      · exact dvd_trans (hp.dvd_of_dvd_pow h) hCR
      · exact dvd_trans h hAR }

end Q13Lift

namespace Q13Lift
open Q17

private lemma splitOffset (A M : ℕ) (hA : 0 < A) (hM : 0 < M) (hAM : A ∣ M)
    (h24 : 24 ∣ M) (x y r s : ℤ) (hx : M.Coprime x.natAbs) (hy : M.Coprime y.natAbs) :
    ∃ k j : ℤ, ∃ C : ℕ, 0 < C ∧ (C : ℤ) = r + A*k ∧
      Nat.Coprime (M*C) (x+2*r*k+A*k^2+2*s*j+A*j^2).natAbs ∧
      Nat.Coprime (M*C) (y+2*r*k+A*k^2+2*(s-A)*j+A*j^2).natAbs := by
  let k := (M : ℤ) * (r.natAbs + 1 : ℤ)
  have hk : (0 : ℤ) < k := by dsimp only [k]; positivity
  have hC : 0 < r + A*k := by
    have hAM' : (1 : ℤ) ≤ (A:ℤ)*M := by exact_mod_cast Nat.mul_pos hA hM
    have hs := mul_le_mul_of_nonneg_right hAM' (show (0:ℤ) ≤ (r.natAbs : ℤ) + 1 by positivity)
    dsimp only [k]
    rw [← mul_assoc]
    simp only [one_mul] at hs
    omega
  let C := (r + A*k).toNat
  have hC' : (C : ℤ) = r + A*k := Int.toNat_of_nonneg hC.le
  have hCp : 0 < C := by omega
  have hu (u : ℤ) (hu : Nat.Coprime M u.natAbs) :
      Nat.Coprime M (u + 2*r*k + A*k^2).natAbs := by
    apply (auxUnit _ _).mpr
    intro p hp hd
    have hk' : (k : ZMod p) = 0 := by simp [k, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
    simpa [hk'] using (auxUnit _ _).mp hu p hp hd
  obtain ⟨j,hj,hj'⟩ := shiftCRT (A:ℤ) (2*s) _ (2*(s-A)) _ M C hM.ne' hCp.ne'
    (by simpa using hAM) h24 (hu x hx) (hu y hy)
  exact ⟨k,j,C,hCp,hC',hj,hj'⟩

end Q13Lift

namespace Q13Lift
open Q17

private def BigPrime (x : ℤ) : Prop := 2 < x ∧ x.natAbs.Prime

private def effect (A r s f g U V Z T : ℤ) : ℤ :=
    2*r*U + 2*f*V + 2*g*Z + 2*s*T + A*(U^2+3*V^2+3*Z^2+T^2)

set_option maxHeartbeats 800000 in
private lemma scaledLift (A M : ℕ) (hA : 0 < A) (hM : 0 < M) (hAM : A ∣ M)
    (h24 : 24 ∣ M) (hsm : ∀ p : ℕ, p.Prime → p ≤ 10^12 → p ∣ M)
    (x y r s f g : ℤ) (hx : M.Coprime x.natAbs) (hy : M.Coprime y.natAbs)
    (h : ∀ P : Params, Success P) :
    ∃ U V Z T : ℤ,
      BigPrime (x + effect A r s f g U V Z T) ∧
      BigPrime (y + effect A r s f g U V Z T - 2*A*T) := by
  obtain ⟨k,j,C,hC,hC',hc,hc'⟩ := splitOffset A M hA hM hAM h24 x y r s hx hy
  let R := M*C
  let c := x+2*r*k+A*k^2+2*s*j+A*j^2
  let c' := y+2*r*k+A*k^2+2*(s-A)*j+A*j^2
  have hR : 0 < R := Nat.mul_pos hM hC
  let P := makeParams A C R c c' f g (s+A*j) hA hC hR
    (fun p hp hs => dvd_mul_of_dvd_left (hsm p hp hs) _)
    (dvd_mul_of_dvd_left hAM _) (dvd_mul_left _ _) hc hc'
  obtain ⟨u,v,z,t,h₁,h₂,h₃,h₄⟩ := h P
  let L := 2 * (C:ℤ) * R
  let U := k+L*u
  let V := L*C*v
  let Z := L*C*z
  let T := j+L*C*t
  refine ⟨U,V,Z,T,?_,?_⟩
  · have hl : x + effect A r s f g U V Z T = P.left u v z t := by
      dsimp only [effect,P,Params.left,Params.F,makeParams,c,U,V,Z,T,L]
      push_cast
      linear_combination -4*(C:ℤ)*R*u*hC'
    rw [hl]
    exact ⟨h₁,h₂⟩
  · have hr : y + effect A r s f g U V Z T - 2*A*T = P.right u v z t := by
      dsimp only [effect,P,Params.right,Params.F,makeParams,c',U,V,Z,T,L]
      push_cast
      linear_combination -4*(C:ℤ)*R*u*hC'
    rw [hr]
    exact ⟨h₃,h₄⟩

end Q13Lift

namespace Q13Lift
open Q17

private lemma getMod (A B : ℕ) (hA : 0 < A) :
    ∃ M : ℕ, 0 < M ∧ A ∣ M ∧ 24 ∣ M ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
  refine ⟨24*A*B.factorial, Nat.mul_pos (Nat.mul_pos (by decide) hA)
    (Nat.factorial_pos B), dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
  exact fun p hp h => dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _

private lemma coords (a b c d : ℤ) (h : ∀ P : Params, Success P) (hw : Even (a+b+c+d)) :
    ∃ x i j k : ℤ, BigPrime (norm4 x i j k) ∧ BigPrime (norm4 (a-x) (b-i) (c-j) (d-k)) := by
  by_cases ha : 0 < norm4 a b c d
  · let A := (norm4 a b c d).toNat
    have hA : 0 < A := by omega
    have ha' : (A : ℤ) = norm4 a b c d := Int.toNat_of_nonneg ha.le
    obtain ⟨M,hM,hAM,h24,hsm⟩ := getMod A (10^12) hA
    obtain ⟨y,hx,hy⟩ := offsetCRT (norm4 (a-1) b c d) b (oddBase a b c d hw) M hM.ne'
    obtain ⟨U,V,Z,T,hl,hr⟩ := scaledLift A M hA hM hAM h24 hsm _ _
      (a*y-b) (a+b*y) (-3*(c+y*d)) (3*(y*c-d)) hx hy h
    rw [ha'] at hl hr
    refine ⟨R0 a b c d U V Z T, R1 a b c d y U V Z T, R2 a b c d U V Z T,
      R3 a b c d U V Z T, ?_, ?_⟩
    · rw [(normPair a b c d y U V Z T).1]
      exact hl
    · rw [(normPair a b c d y U V Z T).2]
      exact hr
  · unfold norm4 at ha
    have hz : a^2 = 0 ∧ b^2 = 0 ∧ c^2 = 0 ∧ d^2 = 0 := by
      have := sq_nonneg a
      have := sq_nonneg b
      have := sq_nonneg c
      have := sq_nonneg d
      omega
    simp only [sq_eq_zero_iff] at hz
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hz
    refine ⟨0,0,1,0,?_,?_⟩ <;> unfold BigPrime norm4 <;> decide

private lemma oddNorm (a b c d : ℤ) (h : BigPrime (norm4 a b c d)) :
    ((a + b + c + d : ℤ) : ZMod 2) = 1 := by
  have hs (x : ZMod 2) : x^2 = x := by revert x; decide
  have hn : (norm4 a b c d : ZMod 2) ≠ 0 := by
    intro e
    have hd : 2 ∣ (norm4 a b c d).natAbs := Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h.2).mp hd
    have := h.1
    omega
  unfold norm4 at hn
  push_cast at hn ⊢
  simp only [hs, show (3 : ZMod 2) = 1 by decide, one_mul] at hn
  have ho : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact ho _ hn

theorem conclude (h : ∀ P : Q17.Params, Q17.Success P) : (by
  classical
  exact
    let Q13 := QuaternionAlgebra ℤ (-1) 0 (-3)
    let isOddPrime13 : (Q13 → Prop) := fun q =>
      2 < q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2 ∧
      (q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q13,
      (∃ p q : Q13, isOddPrime13 p ∧ isOddPrime13 q ∧ p + q = w) ↔
      Even (w.re + w.imI + w.imJ + w.imK)) := by
  dsimp only
  intro w
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hl := oddNorm p.re p.imI p.imJ p.imK hp
    have hr := oddNorm q.re q.imI q.imJ q.imK hq
    apply ZMod.intCast_eq_zero_iff_even.mp
    change (((p.re + q.re) + (p.imI + q.imI) + (p.imJ + q.imJ) + (p.imK + q.imK) : ℤ) : ZMod 2) = 0
    push_cast at hl hr ⊢
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination hl + hr + hz
  · intro hw
    obtain ⟨x,i,j,k,hp,hq⟩ := coords w.re w.imI w.imJ w.imK h hw
    refine ⟨⟨x,i,j,k⟩,⟨w.re-x,w.imI-i,w.imJ-j,w.imK-k⟩,hp,hq,?_⟩
    apply QuaternionAlgebra.ext <;> simp

end Q13Lift

theorem Conjectures.Goldbach.AgfQuatOneThreeAllspaceOddprimeIffConjecture : (
by
  classical
  exact
    let isOddPrime13 : QuaternionAlgebra ℤ (-1) 0 (-3) → Prop := fun q =>
      2 < q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2 ∧
      (q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2).natAbs.Prime
    ∀ w : QuaternionAlgebra ℤ (-1) 0 (-3),
      (Even (w.re + w.imI + w.imJ + w.imK) ↔
        (∃ p q : QuaternionAlgebra ℤ (-1) 0 (-3), isOddPrime13 p ∧ isOddPrime13 q ∧ p + q = w))
) := by
  classical
  have h : ∀ P : Q17.Params, Q17.Success P := by
    intro P
    have hw := Q17.polyBounded P
    have hm := Q17.approx P (Q17.tiles P)
    have hp := Q17MaxTrack4.assembly_from_tracks P.poly (Q17.M P) hw hm
      (Q17MaxTrack1.archMain_real_and_lower P.poly)
      (Q17MaxTrack2.minor_arc_integral_bound P.poly hw) (Q17.cq_eventually P P.ww)
    obtain ⟨T,hr,hpos⟩ := ((Q17.eventually_ready P).and hp).exists
    exact Q17.extract P hr hpos
  dsimp only
  intro w
  exact (Q13Lift.conclude h w).symm
