import Conjectures.Goldbach.FctCube9.RationalDouble
namespace FctCube9.Rational

private theorem drop_sq {p y b : ℤ} (hp : Prime p) (e : y^2 = p^2*b) :
    ∃ z : ℤ, z^2 = b := by
  have h : p ∣ y^2 := ⟨p*b, by rw [e]; ring⟩
  obtain ⟨z,hz⟩ := hp.dvd_of_dvd_pow h
  rw [hz,mul_pow] at e
  exact ⟨z,mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) e⟩

private theorem high2 {y : ℤ} (h : (32:ℤ) ∣ y^2) : (8:ℤ) ∣ y := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨r,hr⟩ := Int.prime_two.dvd_of_dvd_pow (show 2 ∣ y^2 from ⟨16*b, by omega⟩)
  rw [hr] at hb
  have he : r^2 = 8*b := by nlinarith
  obtain ⟨s,hs⟩ := Int.prime_two.dvd_of_dvd_pow (show 2 ∣ r^2 from ⟨4*b, by omega⟩)
  rw [hs] at he
  have hf : s^2 = 2*b := by nlinarith
  obtain ⟨t,ht⟩ := Int.prime_two.dvd_of_dvd_pow (show 2 ∣ s^2 from ⟨b,hf⟩)
  exact ⟨t, by omega⟩

private theorem high3 {y b : ℤ} (h : y^2 = 27*b) : 3 ∣ b := by
  obtain ⟨r,hr⟩ := drop_sq Int.prime_three (b:=3*b) (y:=y) (by rw [h]; ring)
  obtain ⟨s,hs⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ r^2 from ⟨b,hr⟩)
  rw [hs] at hr
  exact ⟨s^2,by nlinarith⟩

private theorem no32 {d u v k : ℤ} (hd : Cases d) (hc : IsCoprime u v)
    (hN : k ∣ N d u v) (hF : k ∣ 4*F d u v) : ¬32 ∣ k := by
  intro he
  have hz : (32:ℤ) ∣ (3*u^2 + 9*(d*v)^2)^2 := by
    apply dvd_trans he
    rw [show (3*u^2 + 9*(d*v)^2)^2 = N d u v + 2*u*(4*F d u v) by unfold N F; ring]
    exact dvd_add hN (dvd_mul_of_dvd_right hF _)
  have h8 := high2 hz
  have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
  push_cast at hmod
  have test : ∀ x y : ZMod 8, 3*x^2+9*y^2=0 → x.val % 2=0 ∧ y.val % 2=0 := by decide
  obtain ⟨ha,hb⟩ := test (u:ZMod 8) ((d*v:ℤ):ZMod 8) (by push_cast; exact hmod)
  have hu := ZMod.val_intCast (n:=8) u
  have hv := ZMod.val_intCast (n:=8) (d*v)
  change ((u:ZMod 8).val:ℤ) = u % 8 at hu
  change (((d*v:ℤ):ZMod 8).val:ℤ) = (d*v) % 8 at hv
  have he1 : 2 ∣ u := by omega
  have he2 : 2 ∣ d*v := by omega
  have hd2 : IsCoprime (2:ℤ) d := by
    rw [Int.prime_two.coprime_iff_not_dvd]
    rcases hd with rfl|rfl|rfl <;> decide
  exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' he1 (hd2.dvd_of_dvd_mul_left he2))

private theorem no27 {d u v k y : ℤ} (hd : Cases d) (hc : IsCoprime u v)
    (hs : y^2 = F d u v) (hN : k ∣ N d u v) (hF : k ∣ 4*F d u v) : ¬27 ∣ k := by
  intro he
  have h3 : 3 ∣ u^4 := by
    have h3n : 3 ∣ N d u v := dvd_trans (by decide : (3:ℤ) ∣ 27) (dvd_trans he hN)
    rw [show u^4 = N d u v + 3*(6*d^2*u^2*v^2-48*d^3*u*v^3-27*d^4*v^4) by unfold N; ring]
    exact dvd_add h3n (dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have hv : ¬ 3 ∣ v^3 := by
    intro hv
    exact Int.prime_three.not_isUnit
      (hc.isUnit_of_dvd' ⟨r,hr⟩ (Int.prime_three.dvd_of_dvd_pow hv))
  rcases hd with rfl|hd
  · have hh := dvd_trans he hF
    rw [hr, show 4*F 1 (3*r) v = 27*(4*r^3+4*r*v^2) - 72*v^3 by unfold F; ring] at hh
    omega
  · obtain ⟨a,ha⟩ : ∃ a : ℤ, d=3*a ∧ (a=1 ∨ a= -1) := by
      rcases hd with h|h
      · exact ⟨1,by omega⟩
      · exact ⟨-1,by omega⟩
    obtain ⟨hd,ha⟩ := ha
    rw [hd,hr] at hs
    unfold F at hs
    have hbr : 3 ∣ r^3 + 9*a^2*r*v^2 - 18*a^3*v^3 :=
      high3 (y:=y) (by rw [hs]; ring)
    rw [show r^3 + 9*a^2*r*v^2 - 18*a^3*v^3 =
      r^3 + 3*(3*a^2*r*v^2-6*a^3*v^3) by ring] at hbr
    have hrr : 3 ∣ r^3 := by omega
    obtain ⟨l,hl⟩ := Int.prime_three.dvd_of_dvd_pow hrr
    rw [hl] at hs
    obtain ⟨z,hz⟩ := drop_sq Int.prime_three
      (b:=27*(3*l^3+3*a^2*l*v^2-2*a^3*v^3)) (y:=y) (by rw [hs]; ring)
    have hh := high3 hz
    rw [show 3*l^3+3*a^2*l*v^2-2*a^3*v^3 =
      3*(l^3 + a^2*l*v^2) - (2*a^3)*v^3 by ring] at hh
    have hvv : 3 ∣ (2*a^3)*v^3 := by omega
    have ca : IsCoprime (3:ℤ) (2*a^3) := by
      rw [Int.prime_three.coprime_iff_not_dvd]
      rcases ha with rfl|rfl <;> decide
    exact hv (ca.dvd_of_dvd_mul_left hvv)


private theorem compress (n : ℕ) (h : n ∣ 2^6*3^11)
    (h2 : ¬32 ∣ n) (h3 : ¬27 ∣ n) : n ∣ 144 := by
  have ht := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h
  have ha : Nat.gcd n (2^6) ∣ 16 := by
    obtain ⟨m,hm,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right n (2^6))
    have hq := Nat.gcd_dvd_left n (2^6)
    rw [e] at hq ⊢
    by_cases hp : m ≤ 4
    · exact pow_dvd_pow (2:ℕ) hp
    · exact (h2 (dvd_trans (show 2^5 ∣ (2:ℕ)^m from pow_dvd_pow _ (by omega)) hq)).elim
  have hb : Nat.gcd n (3^11) ∣ 9 := by
    obtain ⟨m,hm,e⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.gcd_dvd_right n (3^11))
    have hq := Nat.gcd_dvd_left n (3^11)
    rw [e] at hq ⊢
    by_cases hp : m ≤ 2
    · exact pow_dvd_pow (3:ℕ) hp
    · exact (h3 (dvd_trans (show 3^3 ∣ (3:ℕ)^m from pow_dvd_pow _ (by omega)) hq)).elim
  exact dvd_trans ht (Nat.mul_dvd_mul ha hb)

theorem common_divisor {d u v k y : ℤ} (hd : Cases d) (hc : IsCoprime u v)
    (hs : y^2 = F d u v) (hN : k ∣ N d u v) (hD : k ∣ D d u v) : k ∣ 144 := by
  have hnc : IsCoprime (N d u v) v := by
    unfold N
    convert (hc.pow_left (m:=4)).add_mul_right_left
      (-18*d^2*u^2*v + 144*d^3*u*v^2 + 81*d^4*v^3) using 1
    ring
  have hkv := hnc.of_isCoprime_of_dvd_left hN
  have hr : k ∣ 15552*d^6*v^7 := by
    rw [show 15552*d^6*v^7 = 4*(u^2+12*d^2*v^2)*v*N d u v -
      (u^3-15*d^2*u*v^2+162*d^3*v^3)*D d u v by unfold N D F; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right hD _)
  have hb : k ∣ 11337408 := by
    apply dvd_trans ((hkv.pow_right (n:=7)).dvd_of_dvd_mul_right hr)
    rcases hd with rfl|rfl|rfl <;> decide
  have hf : k ∣ 4*F d u v := by
    apply hkv.dvd_of_dvd_mul_right
    rw [show 4*F d u v*v = D d u v by unfold D; ring]
    exact hD
  have h2 := no32 hd hc hN hf
  have h3 := no27 hd hc hs hN hf
  apply Int.natAbs_dvd_natAbs.mp
  apply compress k.natAbs (Int.natAbs_dvd_natAbs.mpr hb)
  · exact fun h => h2 (Int.natAbs_dvd_natAbs.mp h)
  · exact fun h => h3 (Int.natAbs_dvd_natAbs.mp h)



end FctCube9.Rational
