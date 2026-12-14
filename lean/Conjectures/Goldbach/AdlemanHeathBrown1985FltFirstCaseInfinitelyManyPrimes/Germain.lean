import Mathlib.NumberTheory.FLT.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace AdlemanHB
open Finset

-- Work with a difference of powers, so the same factorization applies to each side.
private def quotientSum {R : Type*} [CommRing R] (n : ℕ) (a b : R) : R :=
  ∑ j ∈ range n, a^j * b^(n-1-j)

private theorem factorization (p : ℕ) (a b : ℤ) :
    (a-b) * quotientSum p a b = a^p-b^p := by
  rw [mul_comm]
  exact geom_sum₂_mul a b p

private theorem cast_sum (p q : ℕ) (a b : ℤ) :
    ((quotientSum p a b : ℤ) : ZMod q) = quotientSum p (a : ZMod q) (b : ZMod q) := by
  simp [quotientSum]

private theorem diagonal {R : Type*} [CommRing R] (p : ℕ) (a : R) :
    quotientSum p a a = p*a^(p-1) := geom_sum₂_self a p

private theorem extract {a b c : ℤ} {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hab : IsCoprime a b) (hpc : ¬(p:ℤ) ∣ c) (hf : a^p-b^p=c^p) :
    (∃ u : ℤ, a-b=u^p) ∧ ∃ v : ℤ, quotientSum p a b=v^p := by
  have he := (factorization p a b).trans hf
  apply Int.eq_pow_of_mul_eq_pow_odd _ ho he
  apply isCoprime_of_prime_dvd
  · rintro ⟨hz, _⟩
    rw [hz, zero_mul] at he
    exact hpc ((eq_zero_of_pow_eq_zero he.symm) ▸ dvd_zero _)
  · intro r hr hd hs
    let q := r.natAbs
    have hqr : Associated r (q:ℤ) := Int.associated_natAbs r
    have hq : Nat.Prime q := Int.prime_iff_natAbs_prime.mp hr
    have : Fact q.Prime := ⟨hq⟩
    have hev : (b : ZMod q) = (a : ZMod q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub b a q).mpr (hqr.dvd_iff_dvd_left.mp hd)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hqr.dvd_iff_dvd_left.mp hs)
    rw [cast_sum, hev, diagonal] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff ..).mp h
      have hqp' : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      have hdiv : (p:ℤ) ∣ (a-b)*quotientSum p a b :=
        dvd_mul_of_dvd_left (hqp' ▸ hqr.dvd_iff_dvd_left.mp hd) _
      rw [he] at hdiv
      exact hpc ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdiv)
    · have ha0 := eq_zero_of_pow_eq_zero h
      obtain ha := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0
      obtain hb := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp (hev.trans ha0)
      exact (Nat.prime_iff_prime_int.mp hq).not_isUnit (hab.isUnit_of_dvd' ha hb)

private theorem zero_of_powers {p q : ℕ} [Fact q.Prime] (ho : Odd p)
    (hn : ∀ x y : ZMod q, x ≠ 0 → y ≠ 0 → x^p ≠ 1+y^p)
    {u v w : ZMod q} (he : u^p+v^p+w^p=0) : u=0 ∨ v=0 ∨ w=0 := by
  by_contra! H
  obtain ⟨hu,hv,hw⟩ := H
  apply hn ((-w)/v) (u/v) (div_ne_zero (neg_ne_zero.mpr hw) hv) (div_ne_zero hu hv)
  rw [div_pow, div_pow, ho.neg_pow]
  field_simp
  linear_combination -he

private theorem pair_factors {p : ℕ} (hp : p.Prime) (ho : Odd p) {a b c : ℤ}
    (hab : IsCoprime a b) (hc : ¬(p:ℤ) ∣ c) (hs : a^p+b^p+c^p=0) :
    (∃ d : ℤ, a+b=d^p) ∧ ∃ e : ℤ, quotientSum p a (-b)=e^p := by
  have h := extract (a := a) (b := -b) (c := -c) hp ho hab.neg_right
    (by simpa only [dvd_neg] using hc) (by rw [ho.neg_pow, ho.neg_pow]; linear_combination hs)
  simpa only [sub_neg_eq_add] using h

private theorem obstruct {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (ho : Odd p)
    (hn : ∀ x y : ZMod q, x ≠ 0 → y ≠ 0 → x^p ≠ 1+y^p)
    (he : ∀ t : ZMod q, t^p ≠ (p:ZMod q)) {a b c : ℤ}
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (ha : ¬(p:ℤ) ∣ a) (hb : ¬(p:ℤ) ∣ b) (hc : ¬(p:ℤ) ∣ c)
    (h : a^p+b^p+c^p=0) (hc0 : (c : ZMod q)=0) : False := by
  have qprime := Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)
  have hqc := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hc0
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => qprime.not_isUnit
    (hca.isUnit_of_dvd' hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp h0))
  have hb0 : (b : ZMod q) ≠ 0 := fun h0 => qprime.not_isUnit
    (hbc.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h0) hqc)
  obtain ⟨⟨d,hd⟩,e,hE⟩ := pair_factors hp ho hab hc h
  obtain ⟨f,hf⟩ := (pair_factors hp ho hbc ha (by linear_combination h)).1
  obtain ⟨g,hg⟩ := (pair_factors hp ho hca hb (by linear_combination h)).1
  have hF : (f : ZMod q)^p = b := by exact_mod_cast (show ((f^p:ℤ):ZMod q)=b by rw [← hf]; push_cast; rw [hc0,add_zero])
  have hG : (g : ZMod q)^p = a := by exact_mod_cast (show ((g^p:ℤ):ZMod q)=a by rw [← hg]; push_cast; rw [hc0,zero_add])
  have hD : (d : ZMod q)^p = (a : ZMod q)+b := by exact_mod_cast congrArg (Int.castRingHom (ZMod q)) hd.symm
  have htri : (d:ZMod q)^p + (-(f:ZMod q))^p + (-(g:ZMod q))^p = 0 := by
    rw [ho.neg_pow,ho.neg_pow,hD,hF,hG]; ring
  have hd0 : (d : ZMod q) = 0 := by
    rcases zero_of_powers ho hn htri with hz|hz|hz
    · exact hz
    · exact False.elim (hb0 (hF.symm.trans (by rw [neg_eq_zero.mp hz,zero_pow hp.ne_zero])))
    · exact False.elim (ha0 (hG.symm.trans (by rw [neg_eq_zero.mp hz,zero_pow hp.ne_zero])))
  have hba : -(b : ZMod q) = a := by
    rw [hd0,zero_pow hp.ne_zero] at hD
    linear_combination hD
  have hco : (e:ZMod q)^p=(p:ZMod q)*(a:ZMod q)^(p-1) := by
    calc
      _ = ((quotientSum p a (-b) : ℤ) : ZMod q) := by rw [hE]; push_cast; rfl
      _ = _ := by rw [cast_sum, Int.cast_neg, hba, diagonal]
  have hg0 : (g:ZMod q) ≠ 0 := fun h0 => ha0 (hG.symm.trans (by rw [h0,zero_pow hp.ne_zero]))
  apply he ((e:ZMod q)/(g:ZMod q)^(p-1))
  rw [div_pow,hco,← hG,pow_right_comm (g:ZMod q) p (p-1)]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hg0))

theorem germain {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (ho : Odd p)
    (hn : ∀ x y : ZMod q, x ≠ 0 → y ≠ 0 → x^p ≠ 1+y^p)
    (he : ∀ t : ZMod q, t^p ≠ (p:ZMod q)) (x y z : ℤ)
    (hnd : ¬(p:ℤ) ∣ x*y*z) : x^p+y^p≠z^p := by
  intro hf
  let S : Finset ℤ := {x,y,-z}
  let D := S.gcd id
  obtain ⟨a,ha⟩ : D ∣ x := Finset.gcd_dvd (by simp [S])
  obtain ⟨b,hb⟩ : D ∣ y := Finset.gcd_dvd (by simp [S])
  obtain ⟨c,hc⟩ : D ∣ -z := Finset.gcd_dvd (by simp [S])
  have hz : z = -(D*c) := by linear_combination -hc
  have hD : D ≠ 0 := by intro h0; apply hnd; simp [ha,h0]
  have hsum : a^p+b^p+c^p=0 := by
    rw [ha,hb,hz,ho.neg_pow,mul_pow,mul_pow,mul_pow] at hf
    apply (mul_eq_zero.mp (show D^p*(a^p+b^p+c^p)=0 by linear_combination hf)).resolve_left (pow_ne_zero _ hD)
  have hg : ({a,b,c} : Finset ℤ).gcd id = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    apply isUnit_of_associated_mul _ hD
    grw [← Finset.gcd_mul_left', Finset.gcd_eq_gcd_image]
    apply Associated.of_eq
    congr 1
    simp [S,ha,hb,hc]
  have hab := isCoprime_of_gcd_eq_one_of_FLT hg hsum
  have hbc : IsCoprime b c := isCoprime_of_gcd_eq_one_of_FLT (c := a)
    (by rwa [show ({b,c,a}:Finset ℤ) = {a,b,c} by ext; simp [or_comm,or_left_comm]])
    (by linear_combination hsum)
  have hca : IsCoprime c a := isCoprime_of_gcd_eq_one_of_FLT (c := b)
    (by rwa [show ({c,a,b}:Finset ℤ) = {a,b,c} by ext; simp [or_comm,or_left_comm]])
    (by linear_combination hsum)
  have hnabc : ¬(p:ℤ) ∣ a*b*c := by
    intro h
    apply hnd
    rw [ha,hb,hz]
    convert dvd_mul_of_dvd_right h (-(D^3)) using 1; ring
  have hna : ¬(p:ℤ) ∣ a := fun h => hnabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hnb : ¬(p:ℤ) ∣ b := fun h => hnabc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hnc : ¬(p:ℤ) ∣ c := fun h => hnabc (dvd_mul_of_dvd_right h _)
  have hmod : (a:ZMod q)^p+(b:ZMod q)^p+(c:ZMod q)^p=0 := by
    calc
      _ = ((a^p+b^p+c^p : ℤ) : ZMod q) := by push_cast; rfl
      _ = 0 := by rw [hsum, Int.cast_zero]
  rcases zero_of_powers ho hn hmod with hz|hz|hz
  · exact obstruct hp ho hn he hbc hca hab hnb hnc hna (by linear_combination hsum) hz
  · exact obstruct hp ho hn he hca hab hbc hnc hna hnb (by linear_combination hsum) hz
  · exact obstruct hp ho hn he hab hbc hca hna hnb hnc hsum hz

end AdlemanHB
