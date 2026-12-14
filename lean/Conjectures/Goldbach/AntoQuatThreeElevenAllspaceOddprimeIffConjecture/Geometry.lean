import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Common

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,11,33).

namespace Q311

private lemma baseLocal (a c C : ℤ) (hw : Even (a^2 + 11*c^2 + C)) (p : ℕ) (hp : p.Prime) :
    ∃ x z : ZMod p, x^2 + 11*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 11*((c:ZMod p)-z)^2 + C ≠ 0 := by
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
  by_cases h5 : (11 : ZMod p) = 0
  · have h4 := h 2 0 (by simpa using pow_ne_zero 2 h2)
    have h6 : (6:ZMod p) = 0 := by linear_combination 2*h4 - 3*hu + hv
    exact (one_ne_zero : (1:ZMod p) ≠ 0) (by linear_combination 2*h6 - h5)
  · have hu' := h 0 1 (by simpa using h5)
    have hv' := h 0 (-1) (by simpa using h5)
    have h4 := h 2 0 (by simpa using pow_ne_zero 2 h2)
    have h6aux : (6:ZMod p) = 0 := by linear_combination 2*h4 - 3*hu + hv
    apply h2
    linear_combination 7 * h6aux - 2 * (hu' + hv' - hu - hv)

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

theorem baseCRT (a c C : ℤ) (hw : Even (a^2 + 11*c^2 + C)) (M : ℕ) (hM : M ≠ 0) :
    ∃ x z : ℤ, M.Coprime (x^2+11*z^2).natAbs ∧ M.Coprime ((a-x)^2+11*(c-z)^2+C).natAbs := by
  classical
  have hloc (p : ℕ) : ∃ x z : ZMod p, p.Prime → x^2 + 11*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 11*((c:ZMod p)-z)^2 + C ≠ 0 := by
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

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,11,33).

namespace Q311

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

private def makeParams (m A C R : ℕ) (hm : 0 < m) (hm' : m ≤ 3) (c c' b₂ b₃ bt : ℤ)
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
  have hmR (p : ℕ) (hp : p.Prime) (h : p ∣ m) : p ∣ R :=
    hs p hp ((Nat.le_of_dvd hm h).trans (hm'.trans (by decide)))
  have h5R (p : ℕ) (hp : p.Prime) (h : p ∣ 11) : p ∣ R :=
    hs p hp ((Nat.le_of_dvd (by decide : 0 < 11) h).trans (by decide))
  { D := D
    A := A
    a := m*R*A
    b := 11*R*A*C^2
    b4 := 11*m*R*A*C^2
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
    hb4 := by positivity
    hd := by positivity
    hcop := cop _ hc
    hcop' := cop _ hc'
    hsmall := fun p hp h => dvd_mul_of_dvd_right (hs p hp h) _
    hbad := fun p hp h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hD p hp h) _) _
    hsupp4 := by
      intro p hp h
      apply dvd_mul_of_dvd_right
      simp only [hp.dvd_mul] at h
      rcases h with ((((h | h) | h) | h) | h)
      · exact h5R p hp h
      · exact hmR p hp h
      · exact h
      · exact dvd_trans h hAR
      · exact dvd_trans (hp.dvd_of_dvd_pow h) hCR
    hsupp := by
      intro p hp h
      apply dvd_mul_of_dvd_right
      simp only [hp.dvd_mul] at h
      rcases h with ((((h | h) | h) | (((h | h) | h) | h)) | h)
      · exact hmR p hp h
      · exact h
      · exact dvd_trans h hAR
      · exact h5R p hp h
      · exact h
      · exact dvd_trans h hAR
      · exact dvd_trans (hp.dvd_of_dvd_pow h) hCR
      · exact dvd_trans h hAR }

private lemma splitOffset (m A M : ℕ) (hm : 0 < m) (hA : 0 < A) (hM : 0 < M) (hAM : A ∣ M)
    (h24 : 24 ∣ M) (x y r s : ℤ) (hx : M.Coprime x.natAbs) (hy : M.Coprime y.natAbs) :
    ∃ k j : ℤ, ∃ C : ℕ, 0 < C ∧ (C : ℤ) = r + (m:ℤ)*A*k ∧
      Nat.Coprime (M*C) (x+2*r*k+(m:ℤ)*A*k^2+2*s*j+A*j^2).natAbs ∧
      Nat.Coprime (M*C) (y+2*r*k+(m:ℤ)*A*k^2+2*(s-A)*j+A*j^2).natAbs := by
  let k := (M : ℤ) * (r.natAbs + 1 : ℤ)
  have hk : (0 : ℤ) < k := by dsimp only [k]; positivity
  have hC : 0 < r + (m:ℤ)*A*k := by
    have hAM' : (1 : ℤ) ≤ (m:ℤ)*A*M := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hm hA) hM
    have hs := mul_le_mul_of_nonneg_right hAM' (show (0:ℤ) ≤ (r.natAbs : ℤ) + 1 by positivity)
    dsimp only [k]
    rw [← mul_assoc]
    simp only [one_mul] at hs
    omega
  let C := (r + (m:ℤ)*A*k).toNat
  have hC' : (C : ℤ) = r + (m:ℤ)*A*k := Int.toNat_of_nonneg hC.le
  have hCp : 0 < C := by omega
  have hu (u : ℤ) (hu : Nat.Coprime M u.natAbs) :
      Nat.Coprime M (u + 2*r*k + (m:ℤ)*A*k^2).natAbs := by
    apply (auxUnit _ _).mpr
    intro p hp hd
    have hk' : (k : ZMod p) = 0 := by simp [k, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
    simpa [hk'] using (auxUnit _ _).mp hu p hp hd
  obtain ⟨j,hj,hj'⟩ := shiftCRT (A:ℤ) (2*s) _ (2*(s-A)) _ M C hM.ne' hCp.ne'
    (by simpa using hAM) h24 (hu x hx) (hu y hy)
  exact ⟨k,j,C,hCp,hC',hj,hj'⟩

end Q311

namespace Q311

def BigPrime (x : ℤ) : Prop := 2 < x ∧ x.natAbs.Prime

def effect (m A r s f g U V Z T : ℤ) : ℤ :=
    2*r*U + 2*f*V + 2*g*Z + 2*s*T + A*(m*U^2+11*V^2+11*m*Z^2+T^2)

set_option maxHeartbeats 800000 in
theorem scaledLift (m A M : ℕ) (hm : 0 < m) (hm' : m ≤ 3) (hA : 0 < A) (hM : 0 < M) (hAM : A ∣ M)
    (h24 : 24 ∣ M) (hsm : ∀ p : ℕ, p.Prime → p ≤ 10^12 → p ∣ M)
    (x y r s f g : ℤ) (hx : M.Coprime x.natAbs) (hy : M.Coprime y.natAbs)
    (h : ∀ P : Params, Success P) :
    ∃ U V Z T : ℤ,
      BigPrime (x + effect m A r s f g U V Z T) ∧
      BigPrime (y + effect m A r s f g U V Z T - 2*A*T) := by
  obtain ⟨k,j,C,hC,hC',hc,hc'⟩ := splitOffset m A M hm hA hM hAM h24 x y r s hx hy
  let R := M*C
  let c := x+2*r*k+(m:ℤ)*A*k^2+2*s*j+A*j^2
  let c' := y+2*r*k+(m:ℤ)*A*k^2+2*(s-A)*j+A*j^2
  have hR : 0 < R := Nat.mul_pos hM hC
  let P := makeParams m A C R hm hm' c c' f g (s+A*j) hA hC hR
    (fun p hp hs => dvd_mul_of_dvd_left (hsm p hp hs) _)
    (dvd_mul_of_dvd_left hAM _) (dvd_mul_left _ _) hc hc'
  obtain ⟨u,v,z,t,h₁,h₂,h₃,h₄⟩ := h P
  let L := 2 * (C:ℤ) * R
  let U := k+L*u
  let V := L*C*v
  let Z := L*C*z
  let T := j+L*C*t
  refine ⟨U,V,Z,T,?_,?_⟩
  · have hl : x + effect m A r s f g U V Z T = P.left u v z t := by
      dsimp only [effect,P,Params.left,Params.F,makeParams,c,U,V,Z,T,L]
      push_cast
      linear_combination -4*(C:ℤ)*R*u*hC'
    rw [hl]
    exact ⟨h₁,h₂⟩
  · have hr : y + effect m A r s f g U V Z T - 2*A*T = P.right u v z t := by
      dsimp only [effect,P,Params.right,Params.F,makeParams,c',U,V,Z,T,L]
      push_cast
      linear_combination -4*(C:ℤ)*R*u*hC'
    rw [hr]
    exact ⟨h₃,h₄⟩

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,11,33).

namespace Q311

def norm4 (m a b c d : ℤ) : ℤ := a^2+m*b^2+11*c^2+11*m*d^2

private def R0 (m a b c d x U V Z T : ℤ) := x + a*T - m*b*U - 11*c*V - 11*m*d*Z
private def R1 (a b c d U V Z T : ℤ) := b*T + a*U - 11*d*V + 11*c*Z
private def R2 (m a b c d z U V Z T : ℤ) := z + c*T + m*d*U + a*V - m*b*Z
private def R3 (a b c d U V Z T : ℤ) := d*T - c*U + b*V + a*Z

set_option maxHeartbeats 1600000 in
private lemma normPair (m a b c d x z U V Z T : ℤ) :
    let X := R0 m a b c d x U V Z T
    let Y := R1 a b c d U V Z T
    let J := R2 m a b c d z U V Z T
    let K := R3 a b c d U V Z T
    let E := effect m (norm4 m a b c d) (m*(11*z*d-x*b)) (x*a+11*z*c)
      (11*(z*a-x*c)) (-11*m*(x*d+z*b)) U V Z T
    norm4 m X Y J K = x^2+11*z^2 + E ∧
    norm4 m (a-X) (b-Y) (c-J) (d-K) =
      ((a-x)^2+11*(c-z)^2+(m*b^2+11*m*d^2)) + E - 2*norm4 m a b c d*T := by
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
    (hw : Even (a^2 + 11*c^2 + ((m:ℤ)*b^2+11*m*d^2))) :
    ∃ x i j k : ℤ, BigPrime (norm4 m x i j k) ∧ BigPrime (norm4 m (a-x) (b-i) (c-j) (d-k)) := by
  by_cases ha : 0 < norm4 m a b c d
  · let A := (norm4 m a b c d).toNat
    have hA : 0 < A := by omega
    have ha' : (A : ℤ) = norm4 m a b c d := Int.toNat_of_nonneg ha.le
    obtain ⟨M,hM,hAM,h24,hsm⟩ := getMod A (10^12) hA
    obtain ⟨x,z,hx,hy⟩ := baseCRT a c ((m:ℤ)*b^2+11*m*d^2) hw M hM.ne'
    obtain ⟨U,V,Z,T,hl,hr⟩ := scaledLift m A M hm hm' hA hM hAM h24 hsm _ _
      (m*(11*z*d-x*b)) (x*a+11*z*c) (11*(z*a-x*c)) (-11*(m:ℤ)*(x*d+z*b)) hx hy h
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
  simp only [hs, show (11 : ZMod 2) = 1 by decide, one_mul] at hn
  have ho : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact ho _ hn

end Q311

namespace Q311

theorem finishGeom (h : ∀ P : Q311.Params, Q311.Success P) : (
by
  classical
  exact
    let Q311 := QuaternionAlgebra ℤ (-3) 0 (-11)
    let isOddPrime35 : (Q311 → Prop) := fun q =>
      2 < q.re ^ 2 + 3 * q.imI ^ 2 + 11 * q.imJ ^ 2 + 33 * q.imK ^ 2 ∧
      (q.re ^ 2 + 3 * q.imI ^ 2 + 11 * q.imJ ^ 2 + 33 * q.imK ^ 2).natAbs.Prime
    ∀ w : Q311,
      (∃ p q : Q311, isOddPrime35 p ∧ isOddPrime35 q ∧ p + q = w) ↔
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
    have h' : Even (w.re^2+11*w.imJ^2+(((3:ℕ):ℤ)*w.imI^2+11*(3:ℕ)*w.imK^2)) := by
      apply ZMod.intCast_eq_zero_iff_even.mp
      have he := ZMod.intCast_eq_zero_iff_even.mpr hw
      push_cast at he ⊢
      simp only [hs,hm',show (33:ZMod 2) = 1 by decide,show (11:ZMod 2) = 1 by decide,one_mul]
      linear_combination he
    obtain ⟨x,i,j,k,hp,hq⟩ := coords 3 (by decide) (by decide) w.re w.imI w.imJ w.imK h h'
    refine ⟨⟨x,i,j,k⟩,⟨w.re-x,w.imI-i,w.imJ-j,w.imK-k⟩,?_,?_,?_⟩
    · simpa [norm4,BigPrime] using hp
    · simpa [norm4,BigPrime] using hq
    · apply QuaternionAlgebra.ext <;> simp

end Q311

end
