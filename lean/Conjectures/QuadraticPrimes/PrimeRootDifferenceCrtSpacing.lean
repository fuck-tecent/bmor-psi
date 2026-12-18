import Mathlib

/- The two components of the difference are unit multiples of the two roots.
   The spacing follows from consecutive multiples of pq, as in the desk hint. -/
namespace PrimeRootDifferenceAux

def diff (p q r s : ℕ) := (r*q+p*q-s*p) % (p*q)

lemma coords {p q r s : ℕ} (hs : s < q) :
    (diff p q r s : ZMod p) = r*(q:ZMod p) ∧
    (diff p q r s : ZMod q) = -((s:ZMod q)*p) := by
  have hsub : s*p ≤ r*q+p*q := by
    have h := Nat.mul_le_mul_right p hs.le
    rw [mul_comm q p] at h
    exact h.trans (Nat.le_add_left _ _)
  have cut (m : ℕ) (hm : m ∣ p*q) :
      (diff p q r s : ZMod m) = ((r*q+p*q-s*p : ℕ) : ZMod m) :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mpr ((Nat.mod_modEq _ (p*q)).of_dvd hm)
  rw [cut p (dvd_mul_right p q),cut q (dvd_mul_left q p),Nat.cast_sub hsub,Nat.cast_sub hsub]
  simp [Nat.cast_add,Nat.cast_mul]

lemma small_eq {m a b : ℕ} [NeZero m] (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = b) : a = b := by
  have e := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e

lemma root_iff {m r : ℕ} [Fact m.Prime] {c : ZMod m} (hc : c ≠ 0) :
    m ∣ r^2+1 ↔ ((r:ZMod m)*c)^2+c^2 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  rw [show ((r:ZMod m)*c)^2+c^2 = ((r:ZMod m)^2+1)*c^2 by ring]
  simp [hc]

lemma split_iff {p q d : ℕ} (h : Nat.Coprime p q) :
    p*q ∣ d^2+p^2+q^2 ↔
    (d:ZMod p)^2 + (q:ZMod p)^2 = 0 ∧ (d:ZMod q)^2 + (p:ZMod q)^2 = 0 := by
  have e (n : ℕ) : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h' => ⟨dvd_trans (dvd_mul_right _ _) h',dvd_trans (dvd_mul_left _ _) h'⟩,
      fun ⟨u,v⟩ => h.mul_dvd_of_dvd_of_dvd u v⟩
  rw [e,← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp [Nat.cast_add,Nat.cast_pow]

lemma gap {P p q d : ℕ} (hne : p ≠ q) (hp : P < p) (hp' : p ≤ 2*P)
    (hq : P < q) (hq' : q ≤ 2*P) (hd : p*q ∣ d^2+p^2+q^2) : P ≤ d := by
  by_contra! h
  have lo : p*q*2 < d^2+p^2+q^2 := by
    zify at hne ⊢
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hi : d^2+p^2+q^2 < p*q*3 := by
    have hlt := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    zify at hp hp' hq hq' hlt ⊢
    nlinarith only [hlt, mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hp'),
      mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hq'),
      mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le)]
  obtain ⟨k,hk⟩ := hd
  rw [hk] at lo hi
  have := Nat.lt_of_mul_lt_mul_left lo
  have := Nat.lt_of_mul_lt_mul_left hi
  omega

end PrimeRootDifferenceAux

open PrimeRootDifferenceAux Finset

theorem Conjectures.QuadraticPrimes.PrimeRootDifferenceCrtSpacing : (by
  classical
  exact
    ∀ P p q : ℕ, 1 ≤ P → p.Prime → q.Prime → p ≠ q →
      P < p → p ≤ 2*P → P < q → q ≤ 2*P →
      let R := fun m : ℕ => (Finset.range m).filter (fun r => m ∣ r^2+1)
      let D := (Finset.range (p*q)).filter fun d => p*q ∣ d^2+p^2+q^2
      let f := fun z : ℕ × ℕ => (z.1*q+p*q-z.2*p) % (p*q)
      Set.BijOn f (↑(R p ×ˢ R q) : Set (ℕ × ℕ)) (↑D : Set ℕ) ∧
        ∀ d ∈ D, P ≤ min d (p*q-d)) := by
  classical
  intro P p q _ hp hq hne hpL hpU hqL hqU R D f
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hm : 0 < p*q := mul_pos hp.pos hq.pos
  have : NeZero (p*q) := ⟨hm.ne'⟩
  have hqp : (q:ZMod p) ≠ 0 := fun e =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp e))
  have hpq : (p:ZMod q) ≠ 0 := fun e =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp e)).symm
  have src (r s : ℕ) : (r,s) ∈ (↑(R p ×ˢ R q) : Set (ℕ × ℕ)) ↔
      (r < p ∧ p ∣ r^2+1) ∧ (s < q ∧ q ∣ s^2+1) := by simp [R]
  have dst (d : ℕ) : d ∈ (↑D : Set ℕ) ↔ d < p*q ∧ p*q ∣ d^2+p^2+q^2 := by simp [D]
  constructor
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨r,s⟩ h
      obtain ⟨⟨_,hr⟩,hs,hv⟩ := (src r s).mp h
      obtain ⟨a,b⟩ := coords (p:=p) (r:=r) hs
      apply (dst _).mpr
      change diff p q r s < p*q ∧ p*q ∣ (diff p q r s)^2+p^2+q^2
      refine ⟨Nat.mod_lt _ hm,(split_iff hc).mpr ?_⟩
      rw [a,b,neg_sq]
      exact ⟨(root_iff hqp).mp hr,(root_iff hpq).mp hv⟩
    · rintro ⟨r,s⟩ hrs ⟨u,v⟩ huv e
      obtain ⟨⟨hr,_⟩,hs,_⟩ := (src r s).mp hrs
      obtain ⟨⟨hu,_⟩,hv,_⟩ := (src u v).mp huv
      obtain ⟨a,b⟩ := coords (p:=p) (r:=r) hs
      obtain ⟨c,d⟩ := coords (p:=p) (r:=u) hv
      change diff p q r s = diff p q u v at e
      rw [e,c] at a
      rw [e,d] at b
      exact Prod.ext (small_eq hr hu (mul_right_cancel₀ hqp a.symm))
        (small_eq hs hv (mul_right_cancel₀ hpq (neg_injective b.symm)))
    · intro d hd
      obtain ⟨hd',hdiv⟩ := (dst d).mp hd
      obtain ⟨a,b⟩ := (split_iff hc).mp hdiv
      let r := ((d:ZMod p)/q).val
      let s := ((-(d:ZMod q))/p).val
      have hr : r < p := ZMod.val_lt _
      have hs : s < q := ZMod.val_lt _
      have ha : (r:ZMod p)*q = d := by
        unfold r
        rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hqp]
      have hb : (s:ZMod q)*p = -d := by
        unfold s
        rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hpq]
      refine ⟨(r,s),(src r s).mpr ⟨⟨hr,(root_iff hqp).mpr ?_⟩,hs,(root_iff hpq).mpr ?_⟩,?_⟩
      · rwa [ha]
      · rwa [hb,neg_sq]
      · obtain ⟨a',b'⟩ := coords (p:=p) (r:=r) hs
        rw [ha] at a'
        rw [hb,neg_neg] at b'
        change diff p q r s = d
        apply small_eq (Nat.mod_lt _ hm) hd'
        apply (ZMod.chineseRemainder hc).injective
        rw [map_natCast,map_natCast]
        exact Prod.ext a' b'
  · intro d hd
    obtain ⟨hl,hdiv⟩ := (dst d).mp hd
    refine le_min (gap hne hpL hpU hqL hqU hdiv) (gap hne hpL hpU hqL hqU ?_)
    rw [← ZMod.natCast_eq_zero_iff] at hdiv ⊢
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_sub hl.le,ZMod.natCast_self,zero_sub,neg_sq] using hdiv
