import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Core

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Scaled.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27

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
  have h7R (p : ℕ) (hp : p.Prime) (h : p ∣ 7) : p ∣ R :=
    hs p hp ((Nat.le_of_dvd (by decide : 0 < 7) h).trans (by decide))
  { D := D
    A := A
    a := m*R*A
    b := 7*R*A*C^2
    b4 := 7*m*R*A*C^2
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
      · exact h7R p hp h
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
      · exact h7R p hp h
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

end Q27

namespace Q27

def BigPrime (x : ℤ) : Prop := 2 < x ∧ x.natAbs.Prime

def effect (m A r s f g U V Z T : ℤ) : ℤ :=
    2*r*U + 2*f*V + 2*g*Z + 2*s*T + A*(m*U^2+7*V^2+7*m*Z^2+T^2)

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

end Q27
