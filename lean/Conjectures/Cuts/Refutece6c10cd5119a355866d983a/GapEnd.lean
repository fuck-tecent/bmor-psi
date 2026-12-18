import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.GapTests

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672

variable {q : ℕ}

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma abs_case {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ne : a ≠ b) (eq : a+b=2*c) :
    (0<b.natAbs ∧ b.natAbs<a.natAbs ∧
      (a.natAbs+b.natAbs=2*c.natAbs ∨ a.natAbs=b.natAbs+2*c.natAbs)) ∨
    (0<a.natAbs ∧ a.natAbs<b.natAbs ∧
      (b.natAbs+a.natAbs=2*c.natAbs ∨ b.natAbs=a.natAbs+2*c.natAbs)) := by
  omega

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem triple_of_bounded (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) : NoTriple q := by
  intro x y z hx hy hz n e
  have q2 : 2 ≤ q := by unfold PrimeWindow at hq;omega
  have ne : x ≠ y := by intro h;exact n (by rw [h])
  obtain ⟨a,b,c,co,ap,bp,cp,he,nae,_⟩ :=
    primitive_reduction Nat.prime_two q2 hx hy hz (by norm_num;exact e)
  norm_num at he
  have neq : a^q ≠ b^q := ho.strictMono_pow.injective.ne (nae ne)
  have t := abs_case (pow_ne_zero q ap) (pow_ne_zero q bp) (pow_ne_zero q cp) neq he
  simp only [Int.natAbs_pow] at t
  rw [Int.isCoprime_iff_nat_coprime] at co
  rcases t with ⟨_,h,g⟩|⟨_,h,g⟩
  · have h' : b.natAbs < a.natAbs :=
      lt_of_not_ge fun m => h.not_ge (Nat.pow_le_pow_left m _)
    exact rule_two hq bound (Int.natAbs_pos.mpr bp) h' co (z:=c.natAbs) g
  · have h' : a.natAbs < b.natAbs :=
      lt_of_not_ge fun m => h.not_ge (Nat.pow_le_pow_left m _)
    exact rule_two hq bound (Int.natAbs_pos.mpr ap) h' co.symm (z:=c.natAbs) g

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
lemma cancel_scaled {a x y z : ℕ} (hq : PrimeWindow q) (bound : NoBounded q)
    (ha : Coeff a) (hy : 0<y) (hxy : y<x) (eq : EqScaled q a x y z) : False := by
  let g := x.gcd y
  let X := x/g
  let Y := y/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hy
  have ex : g*X=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey : g*Y=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have cp : X.Coprime Y := Nat.coprime_div_gcd_div_gcd gp
  have yp : 0<Y := Nat.pos_of_mul_pos_left (ey.symm ▸ hy : 0<g*Y)
  have ly : Y<X := Nat.lt_of_mul_lt_mul_left (by rwa [ex,ey] : g*Y<g*X)
  have qn : q ≠ 0 := by unfold PrimeWindow at hq;omega
  unfold EqScaled at eq
  have e : g^q*(a*X^q) = g^q*(a*Y^q)+z^q := by
    rw [mul_left_comm (g^q) a,mul_left_comm (g^q) a,←mul_pow,←mul_pow,ex,ey];exact eq
  have d : g^q ∣ z^q := (Nat.dvd_add_right (dvd_mul_right _ _)).mp
    (show g^q ∣ g^q*(a*Y^q)+z^q by rw [←e];exact dvd_mul_right _ _)
  obtain ⟨Z,ez⟩ := (Nat.pow_dvd_pow_iff qn).mp d
  rw [ez,mul_pow,←mul_add] at e
  exact rule_scaled hq bound ha yp ly cp (z:=Z) (Nat.mul_left_cancel (pow_pos gp _) e)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem scaled_of_bounded (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) :
    NoScaled q := by
  intro a ha x y z hy hxy e
  have p := ho.pow_pos_iff.mp hy
  have l : y<x := ho.strictMono_pow.lt_iff_lt.mp hxy
  have zp : 0<z := ho.pow_pos_iff.mp
    (by rw [←e]; have hh := ha.pos;exact mul_pos (by positivity) (sub_pos.mpr hxy))
  have eq : EqScaled q a x.toNat y.toNat z.toNat := by
    unfold EqScaled
    have ex : (a:ℤ)*(x.toNat:ℤ)^q =
        (a:ℤ)*(y.toNat:ℤ)^q+(z.toNat:ℤ)^q := by
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg zp.le,←e]
      ring
    exact_mod_cast ex
  exact cancel_scaled hq bound ha (by omega) (by omega) eq

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 100000 in
theorem AP.binary_end (P : AP) {t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) : False :=
  P.odd_pattern hw hp (by unfold PrimeWindow at hq;omega) ho (triple_of_bounded hq ho bound)
    (scaled_of_bounded hq ho bound)
end Next672
end

end

section

noncomputable section
namespace Next672.Gap
variable {q a d x y z b W : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem use_check (hq : q=5 ∨ q=7) (ha : a ∣ 960) (ap : 0<a)
    (wb : a*(2*b) ≤ W^q) {rs : List (ℕ × ℕ × ℕ)}
    (ok₀ : ok q b rs = true) (test : Check q a b W rs)
    (dp : 0<d) (dl : d<2*x) (xb : x<b) (cop : x.Coprime d) (zp : 0<z)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) : False := by
  obtain ⟨i,w,il,eq⟩ := form hq ha ap dp cop zp e
  have nb := Nat.mul_lt_mul_of_pos_left (show d<2*b by omega) ap
  have wl : w<W := by
    have l : w^q < W^q :=
      (Nat.le_mul_of_pos_left _ (pow_pos (show 0<q by omega) i)).trans_lt
        (by rw [←eq];exact nb.trans_le wb)
    exact lt_of_not_ge fun f => l.not_ge (Nat.pow_le_pow_left f _)
  have ev : ∀ N : ℕ, N=a*d → N=q^i*w^q → sieve q a (N/a) b rs=0 := by
    intro N en em
    rw [em]
    apply test ⟨_,il⟩ ⟨_,wl⟩
    all_goals dsimp;rw [←eq]
    · exact mul_pos ap dp
    · exact nb
    · exact Nat.mul_mod_right _ _
  have v := ev (a*d) rfl eq
  rw [Nat.mul_div_cancel_left _ ap] at v
  have s := sieve_sound xb dl e rs ok₀
  rw [v,Nat.zero_testBit] at s
  contradiction

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem primitive (hq : q=5 ∨ q=7) (ha : Good q a)
    (dp : 0<d) (dl : d<2*x) (xb : x^q < 2^(exponentBound q)) (cop : x.Coprime d)
    (zp : 0<z) (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) : False := by
  have hd : a ∣ 960 := by
    rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl
    all_goals rcases hq with rfl|rfl <;> decide
  have t : 0<a ∧ a≤240 := by
    rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl
    all_goals rcases hq with rfl|rfl <;> decide
  rcases hq with rfl|rfl
  · have l : x<32768 := lt_of_not_ge fun f =>
      xb.not_ge ((show 2^(exponentBound 5) ≤ 32768^5 by decide).trans (Nat.pow_le_pow_left f _))
    exact use_check (.inl rfl) hd t.1 (by omega) ok5 (clear5 ha) dp dl l cop zp e
  · have l : x<256 := lt_of_not_ge fun f =>
      xb.not_ge ((show 2^(exponentBound 7) ≤ 256^7 by decide).trans (Nat.pow_le_pow_left f _))
    exact use_check (.inr rfl) hd t.1 (by omega) ok7 (clear7 ha) dp dl l cop zp e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem impossible (hq : q=5 ∨ q=7) (ha : Good q a) (dp : 0<d)
    (dl : d<2*x) (xb : x^q < 2^(exponentBound q))
    (zp : 0<z) (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) : False := by
  let g := x.gcd d
  let X := x/g
  let D := d/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have ex : g*X=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x d)
  have ed : g*D=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right x d)
  have cp : X.Coprime D := Nat.coprime_div_gcd_div_gcd gp
  have yp : 0<D := Nat.pos_of_mul_pos_left (ed.symm ▸ dp : 0<g*D)
  have ly : D<2*X := Nat.lt_of_mul_lt_mul_left
    (by rwa [mul_left_comm g 2,ex,ed] : g*D<g*(2*X))
  have sm : X^q < 2^(exponentBound q) :=
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ gp).trans ex.le) _).trans_lt xb
  have eq : (g:ℤ)^q*((a:ℤ)*((X:ℤ)^q+((D:ℤ)-X)^q))=(z:ℤ)^q := by
    rw [mul_left_comm, mul_add,←mul_pow,←mul_pow,mul_sub,←Nat.cast_mul,
      ←Nat.cast_mul,ex,ed]
    exact e
  have dv : g^q ∣ z^q := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_pow,Nat.cast_pow,←eq]
    exact dvd_mul_right _ _
  obtain ⟨Z,ez⟩ := (Nat.pow_dvd_pow_iff (show q≠0 by omega)).mp dv
  rw [ez,Nat.cast_mul,mul_pow] at eq
  have nz : (g:ℤ)^q ≠ 0 := pow_ne_zero _ (by positivity)
  exact primitive hq ha yp ly sm cp
    (Nat.pos_of_mul_pos_left (show 0<g*Z by rwa [←ez])) (mul_left_cancel₀ nz eq)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem bounded (hq : q=5 ∨ q=7) : NoBounded q := by
  intro x y z hy hxy lx
  have ho : Odd q := by rcases hq with rfl|rfl <;> decide
  have qp : 0<q := by omega
  have e := Nat.pow_lt_pow_left hxy qp.ne'
  constructor
  · intro eq
    have zp : 0<z := by
      by_contra! g
      rw [Nat.eq_zero_of_le_zero g] at eq
      unfold EqTwo at eq
      rw [zero_pow qp.ne'] at eq
      omega
    have ht : (2:ℤ)^(q-1)*2=2^q := by rw [←pow_succ,Nat.sub_add_cancel qp]
    rcases eq with eq|eq
    · apply impossible hq (a:=2^(q-1)) (.inr rfl) (d:=x+y) (by omega) (by omega) lx
        (z:=2*z) (by omega)
      have c : (x:ℤ)^q+(y:ℤ)^q=2*(z:ℤ)^q := by exact_mod_cast eq
      push_cast
      rw [add_sub_cancel_left,c,←mul_assoc,ht,mul_pow]
    · apply impossible hq (a:=2^(q-1)) (.inr rfl) (d:=x-y) (by omega) (by omega) lx
        (z:=2*z) (by omega)
      have c : (x:ℤ)^q=(y:ℤ)^q+2*(z:ℤ)^q := by exact_mod_cast eq
      push_cast [hxy.le]
      rw [sub_right_comm,sub_self,zero_sub,ho.neg_pow,c,add_right_comm,add_neg_cancel,
        zero_add,←mul_assoc,ht,mul_pow]
  · intro a ha eq
    unfold EqScaled at eq
    have zp : 0<z := by
      have lt := Nat.mul_lt_mul_of_pos_left e ha.pos
      by_contra! g
      rw [Nat.eq_zero_of_le_zero g,zero_pow qp.ne'] at eq
      omega
    apply impossible hq (a:=a) (.inl ha) (d:=x-y) (by omega) (by omega) lx zp
    have c : (a:ℤ)*(x:ℤ)^q=(a:ℤ)*(y:ℤ)^q+(z:ℤ)^q := by exact_mod_cast eq
    rw [Nat.cast_sub hxy.le,sub_right_comm,sub_self,zero_sub,ho.neg_pow,mul_add,mul_neg,c]
    ring

end Next672.Gap
end

end
