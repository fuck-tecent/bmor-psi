import Conjectures.Goldbach.Anon16Fermat5p53.Sieve1061
import Conjectures.Goldbach.Anon16Fermat5p53.Sieve2969
import Conjectures.Goldbach.Anon16Fermat5p53.Sieve3181
import Conjectures.Goldbach.Anon16Fermat5p53.Sieve6679
import Conjectures.Goldbach.Anon16Fermat5p53.Reduction
import Conjectures.Goldbach.Anon16Fermat5p13.BGolden

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/


namespace F553Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 53) (z : G), x * p^a.val = z^53

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 52
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^53
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 52 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^53
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨52,z*p,?_⟩
    change x*p^52 = (z*p)^53
    rw [mul_pow, ← he, pow_succ' p 52, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^53
    rw [← he, show p^a.val = p*p^(a.val-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [←mul_assoc, mul_assoc x (p-1) p, mul_comm (p-1) p, pinv, mul_one]

private theorem smaller {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    (a+b).natAbs < a.natAbs ∨ (b-a).natAbs < b.natAbs := by
  by_contra! hn
  have hlo : -1 ≤ a*a+a*b-b*b := by omega
  have hhi : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · have h : a ≤ 2*b := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b ≤ 0 by omega) (show a+b ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show a+2 ≤ 0 by omega) (show b ≤ 0 by omega)]
  · have h : 2*(-a) ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b+a by omega) (show 0 ≤ b-a by omega),
      mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b-2 by omega)]
  · have h : b ≤ -2*a := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+a ≤ 0 by omega) (show b-a ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show b+2 ≤ 0 by omega)]
  · have h : 2*b ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega),
      mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b by omega)]

private theorem good_unit (x : G) (hx : IsUnit x) : Good x := by
  have hp : IsUnit p := isUnit_iff_exists_inv.mpr ⟨_,pinv⟩
  have hi : IsUnit (p-1) := isUnit_iff_exists_inv.mpr ⟨p, mul_comm p _ ▸ pinv⟩
  induction x using WellFounded.induction
    (measure (fun y : G => y.re.natAbs + y.im.natAbs)).wf with
  | h x ih =>
    obtain ⟨a,b⟩ := x
    have h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 := by
      simpa only [norm_def, one_mul] using
        Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hx)
    by_cases hb : b = 0
    · subst b
      simp only [mul_zero, add_zero, sub_zero] at h
      have ha : IsUnit a := isUnit_of_mul_isUnit_left (Int.isUnit_iff.mpr h)
      rcases Int.isUnit_iff.mp ha with e|e
      · subst a
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^53; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^53; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨52, p, by change p*p^52 = p^53; ring⟩
      · subst b
        exact ⟨52, -p, by change (-p)*p^52 = (-p)^53; ring⟩
    rcases smaller ha hb h with hs|hs
    · apply down
      apply ih _ _ (hx.mul hp)
      change ((⟨a,b⟩:G)*p).re.natAbs + ((⟨a,b⟩:G)*p).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega
    · apply up
      apply ih _ _ (hx.mul hi)
      change ((⟨a,b⟩:G)*(p-1)).re.natAbs +
        ((⟨a,b⟩:G)*(p-1)).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega

theorem fiftyThird_unit (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 53) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^53 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^53)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^53*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^53 ∣ x := by
    have hp : IsCoprime (d^53) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 53
  have h2 : x ∣ d^53 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^53 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 53))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^53) :
    ∃ (a : Fin 53) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^53 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^53 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (F513Golden.bezout _ _)
  obtain ⟨a,z,hz⟩ := fiftyThird_unit u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F553Golden
/- Adapted from Anon16Fermat5p13.BTwist. -/

/- Adapted for exponent 53 from Anon16Fermat5p11, Parts 051 and 059. -/
namespace F553Twist

open Fermat553
variable {q : ℕ} {a : Fin 53} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 53) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^53 = ((v : ZMod q)+(2*p-1)*5^103*(u:ZMod q)^106) * p^a.val

private theorem inverse (h : IsCoprime (q : ℤ) u) :
    ∃ j : ZMod q, (u:ZMod q)*j = 1 := by
  obtain ⟨s,t,ht⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, Int.cast_one] using congrArg (fun i : ℤ => (i: ZMod q)) ht

private theorem axis_nonzero [Fact q.Prime] (h4 : (4:ZMod q) ≠ 0)
    (hd : DWitness u b v w) (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  have hb : (b:ZMod q) ≠ 0 := by
    intro hb
    obtain ⟨s,t,ht⟩ := hd.coprime
    have h := congrArg (fun i : ℤ => (i : ZMod q)) ht
    simp [hu,hb] at h
  intro hv
  apply mul_ne_zero h4 (pow_ne_zero 53 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^53)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 106 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^53 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^53)) :
    test n (coord ((w:ZMod q)*j^53) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^104*(u:ZMod q)^106 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^53) p a = 4*(t*j^2)^53 := by
    calc
      _ = ((w:ZMod q)^2*j^106 + (5^104+2*(2*p-1)*5^103)*((u:ZMod q)*j)^106) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^106 * (((v:ZMod q)+(2*p-1)*5^103*(u:ZMod q)^106) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

theorem pass [Fact q.Prime] (hn : 53*n = q-1) (t : ZMod q) :
    test n (4*t^53) := by
  by_cases ht : t = 0
  · left
    simp [ht]
  right
  rw [mul_pow,←pow_mul,hn,ZMod.pow_card_sub_one_eq_one ht,mul_one]

theorem admissible [hpq : Fact q.Prime] {p r : ZMod q} (hd : DWitness u b v w)
    (hp : LocalPower p a u v) (hr : LocalPower r a u v)
    (h4 : (4:ZMod q) ≠ 0) (hn : 53*n = q-1) : Admissible a n p r := by
  by_cases h : (q:ℤ) ∣ u
  · have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr h
    exact Or.inl ⟨_,axis_nonzero h4 hd hu,axis_test hu hp (pass hn),axis_test hu hr (pass hn)⟩
  · obtain ⟨j,hj⟩ := inverse ((Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).coprime_iff_not_dvd.mpr h)
    exact Or.inr ⟨_,coord_test hd hj hp (pass hn),coord_test hd hj hr (pass hn)⟩

end F553Twist
namespace F553Twist

open Fermat553
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^103*u^106)/2, 5^103*u^106⟩

variable {q : ℕ} {a : Fin 53} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^103*u^106 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^53 + 5^207*(u:ZMod 2)^212 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^53 + 5^207*k^212 → i - 5^103*k^106 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^103*u^106)/2)+1*(5^103*u^106) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^53 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^103*u^106 from rfl] at h
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination hd.curve - h

theorem twice (t : Golden) :
    2*t = algebraMap ℤ Golden t.trace + (2*phi-1)*algebraMap ℤ Golden t.im := by
  have h := QuadraticAlgebra.re_smul_add_im_smul t
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at h
  rw [QuadraticAlgebra.trace_def,map_add,map_mul,map_mul,map_one,map_ofNat]
  unfold phi
  linear_combination -2*h

theorem alpha_twice (hd : DWitness u b v w) :
    2*alpha u v = (v:Golden) + (2*phi-1)*5^103*(u:Golden)^106 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^103*u^106 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^53) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F553Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^53) (5^207*u^212) := by
    exact ((F553Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^53) (v^2) := by
    rw [hd.curve, add_comm]
    exact hcp.add_mul_right_right _
  exact hc.of_isCoprime_of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0))

theorem alpha_coprime (hd : DWitness u b v w) : IsCoprime (alpha u v) (star (alpha u v)) := by
  have h := (coprime_bv hd).map (algebraMap ℤ Golden)
  rw [← alpha_trace hd, ← alpha_norm hd, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨s,t,ht⟩ := h
  refine ⟨s*star (alpha u v)+t,t,?_⟩
  linear_combination ht

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^53)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^53 = ((v:Golden)+(2*phi-1)*5^103*(u:Golden)^106)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

theorem global_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^53) :
    a = 0 := by
  have h1061 := sieve1061 a  (admissible (hpq:=⟨by norm_num⟩) (q:=1061) (n:=20) (p:=460) (r:=602) hd
    (specialize hd he _ (by decide)) (specialize hd he _ (by decide)) (by decide) (by decide))
  have h2969 := sieve2969 a h1061 (admissible (hpq:=⟨by norm_num⟩) (q:=2969) (n:=56) (p:=55) (r:=2915) hd
    (specialize hd he _ (by decide)) (specialize hd he _ (by decide)) (by decide) (by decide))
  have h3181 := sieve3181 a h2969 (admissible (hpq:=⟨by norm_num⟩) (q:=3181) (n:=60) (p:=1042) (r:=2140) hd
    (specialize hd he _ (by decide)) (specialize hd he _ (by decide)) (by decide) (by decide))
  have h6679 := sieve6679 a h3181 (admissible (hpq:=⟨by norm_num⟩) (q:=6679) (n:=126) (p:=1100) (r:=5580) hd
    (specialize hd he _ (by decide)) (specialize hd he _ (by decide)) (by decide) (by decide))
  exact h6679

theorem untwist (hd : DWitness u b v w) : ∃ t : Golden, alpha u v = t^53 := by
  obtain ⟨i,t,ht⟩ := F553Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain rfl := global_sieve hd ht
  exact ⟨t,by simpa using ht⟩

end F553Twist
