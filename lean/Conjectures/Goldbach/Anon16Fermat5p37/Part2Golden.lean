import Conjectures.Goldbach.Anon16Fermat5p37.Part1Arithmetic
import Conjectures.Goldbach.Anon16Fermat5p13.BGolden

/- Adapted from kkkkkkyle, Anon16Fermat5p13.BGolden, BTests and BTwist,
   commit 01d27d29b050b3fcee363eeaadba7c791710b2ff. -/

namespace F537Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 37) (z : G), x * p^a.val = z^37

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 36
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^37
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 36 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^37
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨36,z*p,?_⟩
    change x*p^36 = (z*p)^37
    rw [mul_pow, ← he, pow_succ' p 36, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^37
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
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^37; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^37; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨36, p, by change p*p^36 = p^37; ring⟩
      · subst b
        exact ⟨36, -p, by change (-p)*p^36 = (-p)^37; ring⟩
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

theorem unit37 (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 37) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^37 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^37)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^37*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^37 ∣ x := by
    have hp : IsCoprime (d^37) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 37
  have h2 : x ∣ d^37 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^37 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 37))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^37) :
    ∃ (a : Fin 37) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^37 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^37 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (F513Golden.bezout _ _)
  obtain ⟨a,z,hz⟩ := unit37 u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F537Golden

namespace F537Twist

open Fermat537
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^71*u^74)/2, 5^71*u^74⟩

variable {q : ℕ} {a : Fin 37} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^71*u^74 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^37 + 5^143*(u:ZMod 2)^148 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^37 + 5^143*k^148 → i - 5^71*k^74 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^71*u^74)/2)+1*(5^71*u^74) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^37 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^71*u^74 from rfl] at h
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
    2*alpha u v = (v:Golden) + (2*phi-1)*5^71*(u:Golden)^74 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^71*u^74 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^37) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F513Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^37) (5^143*u^148) := by
    exact ((F513Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^37) (v^2) := by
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

def LocalPower (p : ZMod q) (a : Fin 37) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^37 = ((v : ZMod q)+(2*p-1)*5^71*(u:ZMod q)^74) * p^a.val

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^37)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^37 = ((v:Golden)+(2*phi-1)*5^71*(u:Golden)^74)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

variable {n : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 37) : ZMod q :=
  (r^2 + 5^72 + 2*(2*p-1)*5^71) * p^a.val

def axis (v p : ZMod q) (a : Fin 37) : ZMod q :=
  2*v * p^a.val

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
  apply mul_ne_zero h4 (pow_ne_zero 37 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^37)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 74 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^37 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^37)) :
    test n (coord ((w:ZMod q)*j^37) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^72*(u:ZMod q)^74 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^37) p a = 4*(t*j^2)^37 := by
    calc
      _ = ((w:ZMod q)^2*j^74 + (5^72+2*(2*p-1)*5^71)*((u:ZMod q)*j)^74) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^74 * (((v:ZMod q)+(2*p-1)*5^71*(u:ZMod q)^74) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem pass149 : ∀ t : ZMod 149, test 4 (4*t^37) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem check149 : ∀ a : Fin 37, ∀ r : ZMod 149,
    test 4 (coord r 41 a) → test 4 (coord r 109 a) → a=13 ∨ a=17 ∨ a=24 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem check149zero : ∀ a : Fin 37, ∀ v : ZMod 149, v ≠ 0 →
    test 4 (axis v 41 a) → test 4 (axis v 109 a) → a=0 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem pass1259 : ∀ t : ZMod 1259, test 34 (4*t^37) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem check1259 : ∀ a : Fin 37, (a=13 ∨ a=17 ∨ a=24) → ∀ r : ZMod 1259,
    test 34 (coord r 36 a) → test 34 (coord r 1224 a) → False := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem check1259zero : ∀ a : Fin 37, (a=13 ∨ a=17 ∨ a=24) → ∀ v : ZMod 1259, v ≠ 0 →
    test 34 (axis v 36 a) → test 34 (axis v 1224 a) → False := by decide +kernel

theorem sieve149 (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^37) :
    (a=0 ∧ (149:ℤ) ∣ u) ∨ a=13 ∨ a=17 ∨ a=24 := by
  have hl := specialize hd he (41:ZMod 149) (by decide)
  have hr := specialize hd he (109:ZMod 149) (by decide)
  have nz : (4 : ZMod 149) ≠ 0 := by decide
  have : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  by_cases h : (149:ℤ) ∣ u
  · have hu : (u:ZMod 149) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 149).mpr h
    refine Or.inl ⟨?_,h⟩
    exact check149zero a _ (axis_nonzero nz hd hu)
      (axis_test hu hl pass149) (axis_test hu hr pass149)
  · have cp : IsCoprime ((149:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 149)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    right
    exact check149 a _ (coord_test hd hj hl pass149) (coord_test hd hj hr pass149)

theorem sieve1259 (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^37) (ha : a=13 ∨ a=17 ∨ a=24) :
    False := by
  have hl := specialize hd he (36:ZMod 1259) (by decide)
  have hr := specialize hd he (1224:ZMod 1259) (by decide)
  have nz : (4 : ZMod 1259) ≠ 0 := by decide
  have : Fact (Nat.Prime 1259) := ⟨by norm_num⟩
  by_cases h : (1259:ℤ) ∣ u
  · have hu : (u:ZMod 1259) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1259).mpr h
    exact check1259zero a ha _ (axis_nonzero nz hd hu)
      (axis_test hu hl pass1259) (axis_test hu hr pass1259)
  · have cp : IsCoprime ((1259:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1259)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1259 a ha _ (coord_test hd hj hl pass1259) (coord_test hd hj hr pass1259)

/-- Use both roots of T² - T - 1 modulo 149 and 1259 in specialize.
The case u = 0 in each residue field requires the coprimality in hd. -/
theorem local_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^37) :
    a = 0 ∧ (149:ℤ) ∣ u := by
  exact (sieve149 hd he).resolve_right (sieve1259 hd he)

theorem untwist (hd : DWitness u b v w) :
    (149:ℤ) ∣ u ∧ ∃ t : Golden, alpha u v = t^37 := by
  obtain ⟨i,t,ht⟩ := F537Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain ⟨rfl,hu⟩ := local_sieve hd ht
  exact ⟨hu,t,by simpa using ht⟩

end F537Twist
