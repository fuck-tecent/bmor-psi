import Conjectures.Goldbach.FctCube9.C9CubicFactors
namespace FctCube9.PureCubic

def P (U D : ℤ) := U^3+9*D^2*U-18*D^3
def H (U D : ℤ) := U^2+3*D^2
def c₂ (U D : ℤ) := if 2 ∣ U-3*D then (4:ℤ) else 1
def c₃ (U : ℤ) := if 3 ∣ U then (9:ℤ) else 1

theorem prime_three : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem dvd_U_of_three {U D : ℤ} (h : 3 ∣ P U D) : 3 ∣ U := by
  obtain ⟨z,hz⟩ := h
  apply prime_three.dvd_of_dvd_pow (n:=3)
  refine ⟨z-3*D^2*U+6*D^3,?_⟩
  unfold P at hz
  linear_combination hz

theorem nine_dvd_P {U D : ℤ} (h : 3 ∣ U) : 9 ∣ P U D := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨3*u^3+3*D^2*u-2*D^3,by unfold P; ring⟩

theorem dvd_D_of_twentyseven {U D : ℤ} (hU : 3 ∣ U) (hP : 27 ∣ P U D) : 3 ∣ D := by
  obtain ⟨u,rfl⟩ := hU
  obtain ⟨z,hz⟩ := hP
  apply prime_three.dvd_of_dvd_pow (n:=3)
  refine ⟨D^3+z-u^3-D^2*u,?_⟩
  unfold P at hz
  linarith only [hz]

theorem via_three {u D y : ℤ} (h : y^2=27*P u D) : 3 ∣ D := by
  have hy : 3∣y := prime_three.dvd_of_dvd_pow (n:=2)
    ⟨9*P u D,by rw [h]; ring⟩
  obtain ⟨z,rfl⟩ := hy
  have hz : z^2=3*P u D := by linarith
  have hz3 : 3 ∣ z := prime_three.dvd_of_dvd_pow (n:=2) ⟨_,hz⟩
  obtain ⟨t,rfl⟩ := hz3
  have ht : P u D=3*t^2 := by linarith
  have hu := dvd_U_of_three (D:=D) (U:=u) ⟨_,ht⟩
  obtain ⟨r,hr⟩ := nine_dvd_P (D:=D) hu
  have ht3 : 3 ∣ t := prime_three.dvd_of_dvd_pow (n:=2) ⟨r,by linarith⟩
  obtain ⟨s,rfl⟩ := ht3
  exact dvd_D_of_twentyseven hu ⟨s^2,by rw [ht]; ring⟩

theorem coprime_UD {d U w Y : ℤ} (hd : d = 1 ∨ d = 3 ∨ d = -3)
    (hc : IsCoprime U w) (he : Y^2=P U (d*w^2)) : IsCoprime U (d*w^2) := by
  apply IsCoprime.mul_right _ hc.pow_right
  rcases hd with rfl|hd
  · exact isCoprime_one_right
  have hn : ¬3∣U := by
    rintro ⟨u,rfl⟩
    have h3w : 3 ∣ w := by
      apply prime_three.dvd_of_dvd_pow (n:=2)
      rcases hd with rfl|rfl
      · apply via_three (u:=u) (y:=Y)
        rw [he]; unfold P; ring
      · apply dvd_neg.mp
        apply via_three (u:=u) (y:=Y)
        rw [he]; unfold P; ring
    exact prime_three.not_isUnit (hc.isRelPrime (dvd_mul_right _ _) h3w)
  have hh := (prime_three.coprime_iff_not_dvd.mpr hn).symm
  rcases hd with rfl|rfl
  · exact hh
  · exact hh.neg_right

theorem no_three {U D M : ℤ} (hc : IsCoprime U D) (hm : P U D = c₂ U D*c₃ U*M) :
    ¬ 3 ∣ M := by
  rintro ⟨m,rfl⟩
  have hu := dvd_U_of_three (D:=D) (U:=U) ⟨c₂ U D*c₃ U*m,by rw [hm]; ring⟩
  have hD := dvd_D_of_twentyseven (D:=D) hu ⟨c₂ U D*m, by
    rw [hm,c₃,ite_eq_left hu]; ring⟩
  exact prime_three.not_isUnit (hc.isRelPrime hu hD)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem two_modular : ∀ u d : ZMod 16, (u^2+3*d^2).val % 2 = 0 →
    (u.val % 2=0 ∧ d.val % 2=0) ∨
    ((u-3*d).val % 2=0 ∧ (u^3+9*d^2*u-18*d^3).val≠0) := by decide

theorem no_two {U D M Y : ℤ} (hc : IsCoprime U D) (he : Y^2=P U D)
    (hm : P U D = c₂ U D*c₃ U*M) (h : 2∣H U D) : ¬ 2∣M := by
  have v (x:ℤ) : ((x:ZMod 16).val:ℤ) = x % 16 := by rw [ZMod.val_intCast]; omega
  have even (x:ℤ) : 2∣x ↔ (x:ZMod 16).val % 2=0 := by have := v x; omega
  have hp : (↑(H U D):ZMod 16).val % 2=0 := (even _).mp h
  unfold H at hp
  push_cast at hp
  rcases two_modular U D hp with ⟨hu,hd⟩|⟨h2,h16⟩
  · exact ((show ¬IsUnit (2:ℤ) by decide)
      (hc.isRelPrime ((even _).mpr hu) ((even _).mpr hd))).elim
  have hU : 2∣U-3*D := by apply (even _).mpr; push_cast; exact h2
  rintro ⟨m,rfl⟩
  have h8 : 8 ∣ Y^2 := ⟨c₃ U*m,by rw [he,hm,c₂,ite_eq_left hU]; ring⟩
  have hY : 4∣Y := by
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y^2) 8).mpr (by norm_num; exact h8)
    push_cast at hcast
    have hx := (show ∀ y : ZMod 8, y^2=0 → y.val % 4=0 by decide) Y hcast
    have hh : ((Y:ZMod 8).val : ℤ) = Y % 8 := by rw [ZMod.val_intCast]; omega
    omega
  obtain ⟨z,rfl⟩ := hY
  have hzero : (↑(P U D):ZMod 16)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z^2,by rw [← he]; norm_num; ring⟩
  unfold P at hzero
  push_cast at hzero
  exact h16 (by rw [hzero]; rfl)

theorem gcd_derivative {U D M Y : ℤ} (hc : IsCoprime U D) (he : Y^2=P U D)
    (hm : P U D = c₂ U D*c₃ U*M) : IsCoprime M (3*H U D) := by
  have h3 := prime_three.coprime_iff_not_dvd.mpr (no_three hc hm)
  refine IsCoprime.mul_right h3.symm ?_
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp hpM hpH
  have hpm := Int.natCast_dvd.mpr hpM
  have hph := Int.natCast_dvd.mpr hpH
  have hprime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hnp3 : ¬(p:ℤ)∣3 := fun h => hprime.not_isUnit (h3.isRelPrime h hpm)
  have hnp2 : ¬(p:ℤ)∣2 := by
    intro h
    have h2 : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hH : 2 ∣ H U D := by
      by_contra hn
      exact hprime.not_isUnit ((h2.coprime_iff_not_dvd.mpr hn).isRelPrime h hph)
    exact hprime.not_isUnit ((h2.coprime_iff_not_dvd.mpr (no_two hc he hm hH)).isRelPrime h hpm)
  have hpP : (p:ℤ)∣P U D := by rw [hm]; exact dvd_mul_of_dvd_right hpm _
  have hp72 : (p:ℤ)∣(2:ℤ)^3*3^2*D^4 := by
    rw [show (2:ℤ)^3*3^2*D^4=(U*(U+3*D)+6*D^2)*H U D-P U D*(U+3*D) by
      unfold H P; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hph _) (dvd_mul_of_dvd_left hpP _)
  have hpD : (p:ℤ)∣D := by
    apply hprime.dvd_of_dvd_pow (n:=4)
    exact (hprime.dvd_or_dvd hp72).resolve_left (fun h =>
      (hprime.dvd_or_dvd h).elim (fun h' => hnp2 (hprime.dvd_of_dvd_pow h'))
        (fun h' => hnp3 (hprime.dvd_of_dvd_pow h')))
  have hpU : (p:ℤ)∣U := by
    apply hprime.dvd_of_dvd_pow (n:=2)
    rw [show U^2=H U D-3*D^2 by unfold H; ring]
    exact dvd_sub hph (dvd_mul_of_dvd_right (dvd_pow hpD (by decide : 2≠0)) _)
  exact hprime.not_isUnit (hc.isRelPrime hpU hpD)


end FctCube9.PureCubic
