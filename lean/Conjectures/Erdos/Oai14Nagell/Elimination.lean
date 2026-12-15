import Conjectures.Erdos.Oai14Nagell.Slice
import Conjectures.Erdos.Oai14Nagell.Delta
import Conjectures.Erdos.Oai14Nagell.Index
import Conjectures.Erdos.Oai14Nagell.NoLift
import Conjectures.Erdos.Oai14Nagell.BinTail
import Conjectures.Erdos.Oai14Nagell.Order
import Conjectures.Erdos.Oai14Nagell.Slice

noncomputable section

namespace NagellFive

variable {R : Type} [CommRing R]

lemma unit_nat {n m : ℕ} (h : m.Coprime n) : IsUnit (m:Red R n) := by
  obtain ⟨a,b,ha⟩ := h.cast (R:=Red R n)
  rw [red_n, mul_zero, add_zero] at ha
  exact isUnit_iff_dvd_one.mpr ⟨a,by rw [mul_comm,ha]⟩

lemma unit_divisor {a : R} {n m : ℕ} (h : m.Coprime n) (d : a ∣ (m:R)) :
    IsUnit (red n a) := by
  have h0 := map_dvd (red n) d
  rw [map_natCast] at h0
  exact isUnit_of_dvd_unit h0 (unit_nat h)

namespace Fifth

variable [IsDomain R] [CharZero R] (F : Fifth R)

lemma power_unit {x q : ℕ} {a η : R} (hq : 0< q) (eq : (x:R)-F.z=η*a^q) :
    a ∣ ((1+x+x^2+x^3+x^4 : ℕ):R) := by
  push_cast
  rw [← F.fifth_product, eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a hq.ne') _) _

lemma residue_unit {x l q : ℕ} {a η : R} (lp : l.Prime) (ne : l≠5) (other : l % 5≠1)
    (hq : 0< q) (eq : (x:R)-F.z=η*a^q) : IsUnit (red l a) :=
  unit_divisor (lp.coprime_iff_not_dvd.mpr (prime_away lp ne other)).symm (F.power_unit hq eq)

lemma curve_unit {l:ℕ} (lp : l.Prime) (ne : l≠5) (k : ℕ) :
    IsUnit (red (l^k) (F.curve F.z)) := by
  have cp : Nat.Coprime 5 l := (Nat.coprime_primes Nat.prime_five lp).mpr (Ne.symm ne)
  exact unit_divisor (cp.pow_right k) (by simpa only [Nat.cast_ofNat] using F.curve_dvd_five)

lemma nonzero_residue {x y q:ℕ} {a η : R} (hq : 0< q) (eq : (x:R)-F.z=η*a^q)
    (eqn : 1+x+x^2+x^3+x^4=y^q) (hy : ¬5∣y) : F.toFive a ≠ 0 := by
  have hd := map_dvd F.toFive (F.power_unit hq eq)
  rw [map_natCast,eqn] at hd
  intro he
  rw [he,zero_dvd_iff] at hd
  exact hy (Nat.prime_five.dvd_of_dvd_pow ((CharP.cast_eq_zero_iff (ZMod 5) 5 (y^q)).mp hd))

lemma molded {x q e l : ℕ}
    (he : red l (F.curve (((x:R)-F.z)^e))=(chi q:Red R l)*red l (F.curve F.z)) :
    let z := red l F.z
    (((x:Red R l)-z)^e-((x:Red R l)-z^4)^e)*
      (((x:Red R l)-z^2)^e-((x:Red R l)-z^3)^e) =
      (chi q:Red R l)*((z-z^4)*(z^2-z^3)) := by
  have g : F.curve (((x:R)-F.z)^e) =
      (((x:R)-F.z)^e-((x:R)-F.z^4)^e)*(((x:R)-F.z^2)^e-((x:R)-F.z^3)^e) := by
    simp only [curve,map_sub,map_pow,map_natCast,F.s_z]
    rw [F.sc_z,F.c_z]
  rw [g,F.curve_z] at he
  simpa only [map_mul,map_sub,map_natCast,map_pow] using he

end Fifth

end NagellFive
end



noncomputable section
namespace NagellFive.Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

private lemma cancel_slice {q l d m E r : ℕ} (b : Bool)
    (lp : l.Prime) (neq : l≠5) (mp : 0< m) (dv : l^m∣d) (nd : ¬l^(m+1)∣d)
    (he : 12≤ E) (hr : r=3 ∨ r=7 ∨ r=9 ∨ r=11) (er : E % 10=r % 10)
    (hs : chi q=NagellFive.sign r) (cd : ¬(l:ℤ)∣branch b r)
    (ce : ¬l∣(if r=11 then E.choose 2 else E))
    (test : red (l^(3*m)) (F.curve ((F.center b+(d:R))^E)) =
      red (l^(3*m)) ((chi q:R)*F.curve F.z)) : False := by
  let k : ℕ := if r=11 then 2 else 1
  let L := l^((k+1)*m)
  let u := if r=11 then E.choose 2 else E
  have kl : k=1 ∨ k=2 := by unfold k;split <;> simp
  have lh : L∣l^(3*m) := pow_dvd_pow _ (by rcases kl with h|h <;> rw [h] <;> omega)
  have ld : L∣d^(if r=11 then 3 else 2) := by
    have hc : (if r=11 then 3 else 2)=k+1 := by unfold k; split <;> decide
    rw [hc]
    unfold L
    rw [Nat.mul_comm,pow_mul]
    exact pow_dvd_pow_of_dvd dv _
  have step := F.slice b hr he er ld
  have h := step.symm.trans (red_lower test lh)
  rw [map_mul,map_mul (red L) (chi q:R)] at h
  have hu : IsUnit (red L (F.curve F.z)) := F.curve_unit lp neq ((k+1)*m)
  have g := hu.mul_right_cancel h
  rw [hs,map_add,add_eq_left] at g
  letI := F.red_char L (pow_pos lp.pos _)
  have gz : ((branch b r * (u:ℤ) * (d:ℤ)^k:ℤ):Red R L)=0 := by
    rw [map_mul,map_pow,map_natCast,map_mul,map_natCast,map_intCast] at g
    push_cast
    exact g
  have bad : (L:ℤ) ∣ branch b r * (u:ℤ) * (d:ℤ)^k :=
    (CharP.intCast_eq_zero_iff _ L _).mp gz
  rw [show (L:ℤ)=(l:ℤ)^((k+1)*m) by simp [L]] at bad
  exact not_lift lp mp dv nd cd ce bad

private lemma no_lift_center {q l x D d : ℕ} {η a : R} (b : Bool)
    (lp : l.Prime) (qp : q.Prime) (cannot : ¬l∣q) (nq : ¬5∣q) (odd : Odd q)
    (either : l=2 ∧ q=3 ∨ 7≤ l ∧ ¬ l∣(q-1))
    (div5 : 5∣D) (cop : Nat.Coprime q D) (big : 1< D) (even : l=2 ∨ Even D)
    (dp : 0< d) (dvd : l∣d) (split : (x:R)-F.z=F.center b + (d:R))
    (eq : (x:R)-F.z=η*a^q) (rv : F.c η=η) (uv : IsUnit η)
    (ne : F.toFive a ≠ 0) (good : F.Good l D a) : False := by
  obtain ⟨m,mp,dv,nd⟩ := exact_ord lp dp dvd
  let k := 3*m-1
  have kp : 0 < k := by unfold k;omega
  have de : Even (D*l^k) := by
    rcases even with two|d2
    · rw [two]
      exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self _ kp.ne') _)
    · exact d2.mul_right _
  obtain ⟨E,hE,oE,hm⟩ := lift_index lp qp cannot div5 cop de
  have mp5 : Nat.ModEq 5 (q*E) 1 := hm.of_dvd (dvd_mul_of_dvd_left div5 _)
  have mpl : Nat.ModEq l (q*E) 1 := hm.of_dvd (dvd_mul_of_dvd_right (dvd_pow_self _ kp.ne') _)
  obtain ⟨r,hr,er,hs,cd,ce⟩ := choose_order lp either oE mpl mp5 b
  have le : 1< D*l^k :=
    big.trans_le (Nat.le_mul_of_pos_right _ (pow_pos lp.pos k))
  have g := F.curve_index rv uv eq nq odd ne (F.good_lift good k) oE le hm
  rw [show k+1=3*m by unfold k;omega,split] at g
  apply F.cancel_slice b lp (by omega) mp dv nd hE hr er hs cd ce
  rw [map_mul,map_intCast]
  exact g

private lemma no_lift_pair {q l x D : ℕ} {η a : R} (hx : 1< x)
    (lp : l.Prime) (qp : q.Prime) (cannot : ¬l∣q) (nq : ¬5∣q) (odd : Odd q)
    (either : l=2 ∧ q=3 ∨ 7≤ l ∧ ¬ l∣(q-1))
    (div5 : 5∣D) (cop : Nat.Coprime q D) (big : 1< D) (even : l=2 ∨ Even D)
    (pair : l∣x ∨ l∣x+1)
    (eq : (x:R)-F.z=η*a^q) (rv : F.c η=η) (uv : IsUnit η)
    (ne : F.toFive a ≠ 0) (good : F.Good l D a) : False := by
  rcases pair with h|h
  · exact F.no_lift_center false lp qp cannot nq odd either div5 cop big even
      (by omega) h (by simp only [center,Bool.false_eq_true,ite_false];ring)
      eq rv uv ne good
  · exact F.no_lift_center true lp qp cannot nq odd either div5 cop big even
      (by omega) h (by simp only [center,ite_true,Nat.cast_add,Nat.cast_one];ring)
      eq rv uv ne good

include F in
theorem no_other [IsPrincipalIdealRing R] {x y q : ℕ} (hx : 1< x)
    (qp : q.Prime) (lo : 3≤ q) (hi : q<168) (n5 : q≠5)
    (eqn : 1+x+x^2+x^3+x^4=y^q) : False := by
  have nq : ¬5∣q := fun h =>
    (qp.eq_one_or_self_of_dvd 5 h).elim (by omega) (by omega)
  have odd := qp.odd_of_ne_two (by omega)
  have hy := nonramified lo eqn
  obtain ⟨η,a,uv,rv,eq⟩ := F.extract_real hy nq eqn
  have ne := F.nonzero_residue qp.pos eq eqn hy
  by_cases q3 : q=3
  · subst q
    have good := F.good_two (F.residue_unit Nat.prime_two (by decide) (by decide) qp.pos eq)
    exact F.no_lift_pair hx Nat.prime_two qp (by decide) nq odd
      (Or.inl ⟨rfl,rfl⟩) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by omega) eq rv uv ne good
  have large : 7≤ q := by obtain ⟨k,e⟩ := odd;omega
  obtain ⟨l,e,lp,ll,nl,nl1,other,oe,hm,tab⟩ := auxiliary qp large hi
  have nl5 : l≠5 := by omega
  obtain ⟨d5,cop,ev,big⟩ := modulus_ok lp ll hm
  have good := F.good_full lp nl5 (F.residue_unit lp nl5 other qp.pos eq)
  have test := F.curve_index rv uv eq nq odd ne good oe big hm
  letI := F.red_char l lp.pos
  have phi : 1+red l F.z+(red l F.z)^2+(red l F.z)^3+(red l F.z)^4=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (red l) F.phi
  have cu := F.curve_unit lp nl5 1
  have uu : IsUnit (red l (F.curve F.z)) := by
    have h : ∀ k : ℕ, k=l → IsUnit (red k (F.curve F.z)) → IsUnit (red l (F.curve F.z)) := by
      rintro _ rfl u
      exact u
    exact h _ (pow_one l) cu
  rw [F.curve_z,map_mul,map_sub,map_sub,map_pow,map_pow,map_pow] at uu
  have pair := tab (red l F.z) phi uu x (F.molded test)
  exact F.no_lift_pair hx lp qp nl nq odd (Or.inr ⟨ll,nl1⟩) d5 cop big
    (Or.inr ev) pair eq rv uv ne good

end NagellFive.Fifth
end
