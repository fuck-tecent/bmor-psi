import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part022

/-!
The seventh-power factorization, following Dahmen–Siksek §4.1.
Adapted from the arithmetic in Anon16Fermat5p11.Part022.
-/

namespace F711

def H (x y : ℤ) : ℤ := x^6 - x^5*y + x^4*y^2 - x^3*y^3 + x^2*y^4 - x*y^5 + y^6

theorem factor (x y : ℤ) : (x + y) * H x y = x^7 + y^7 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^7 + y^7 = z^11) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz11 : (p : ℤ) ∣ z^11 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz11
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem common_dvd_seven (hxy : IsCoprime x y) {d : ℤ}
    (hs : d ∣ x+y) (hh : d ∣ H x y) : d ∣ 7 := by
  have hdy : IsCoprime d (y^6) :=
    ((F511Arithmetic.coprime_sum_y hxy).of_isCoprime_of_dvd_left hs).pow_right
  apply hdy.dvd_of_dvd_mul_right
  have h : H x y - (x+y)*(x^5 - 2*x^4*y + 3*x^3*y^2 - 4*x^2*y^3 + 5*x*y^4 - 6*y^5) = 7*y^6 := by
    unfold H
    ring
  rw [← h]
  exact dvd_sub hh (dvd_mul_of_dvd_left hs _)

theorem prime_seven : Prime (7 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)

theorem seven_dvd_sum (he : x^7+y^7 = z^11) (hz : (7 : ℤ) ∣ z) : (7 : ℤ) ∣ x+y := by
  have hp : (7 : ℤ) ∣ (x+y)*H x y := by
    rw [factor, he]
    exact dvd_pow hz (by decide)
  rcases prime_seven.dvd_or_dvd hp with hs|hh
  · exact hs
  · apply prime_seven.dvd_of_dvd_pow (n := 6)
    have h : (x+y)^6 = H x y + 7*(x^5*y + 2*x^4*y^2 + 3*x^3*y^3 + 2*x^2*y^4 + x*y^5) := by
      unfold H
      ring
    rw [h]
    exact dvd_add hh (dvd_mul_right _ _)

private theorem coprime_of_common_seven {u v : ℤ} (h : ¬ (7 : ℤ) ∣ u ∨ ¬ (7 : ℤ) ∣ v)
    (hd : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ 7) : IsCoprime u v := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hu := Int.gcd_dvd_left u v
  have hv := Int.gcd_dvd_right u v
  have hd7 : u.gcd v ∣ 7 := Int.natCast_dvd_ofNat.mp (hd _ hu hv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd7 with he|he
  · exact he
  · rw [he] at hu hv
    exact False.elim (h.elim (fun h' => h' hu) (fun h' => h' hv))

theorem coprime_factors (hxy : IsCoprime x y) (he : x^7+y^7 = z^11)
    (hz : ¬ (7 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_seven _ (fun _ => common_dvd_seven hxy)
  left
  intro hs
  apply hz
  apply prime_seven.dvd_of_dvd_pow (n := 11)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem rebalance (hxy : IsCoprime x y) (hs : (7 : ℤ) ∣ x+y) :
    ∃ k : ℤ, H x y = 7*k ∧ IsCoprime (7*(x+y)) k := by
  have hy : ¬ (7 : ℤ) ∣ y := fun h =>
    prime_seven.not_isUnit ((F511Arithmetic.coprime_sum_y hxy).isUnit_of_dvd' hs h)
  obtain ⟨t, ht⟩ := hs
  let w := t * (2401*t^5 - 2401*t^4*y + 1029*t^3*y^2 - 245*t^2*y^3 + 35*t*y^4 - 3*y^5)
  let k := y^6 + 7*w
  have hk : H x y = 7*k := by
    have hx : x = 7*t-y := by omega
    dsimp only [H, k, w]
    rw [hx]
    ring
  have hk7 : ¬ (7 : ℤ) ∣ k := by
    intro h
    have hy6 : (7 : ℤ) ∣ y^6 := by
      have hi : k - 7*w = y^6 := by dsimp only [k]; ring
      rw [← hi]
      exact dvd_sub h (dvd_mul_right _ _)
    exact hy (prime_seven.dvd_of_dvd_pow hy6)
  refine ⟨k, hk, (prime_seven.coprime_iff_not_dvd.mpr hk7).mul_left ?_⟩
  apply coprime_of_common_seven (Or.inr hk7)
  intro d hds hdk
  apply common_dvd_seven hxy hds
  rw [hk]
  exact dvd_mul_of_dvd_right hdk _

theorem split (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^7 + y^7 = z^11) :
    IsCoprime x y ∧
    ((¬ (7 : ℤ) ∣ z ∧ ∃ a b : ℤ, x+y = a^11 ∧ H x y = b^11) ∨
    ((7 : ℤ) ∣ z ∧ ∃ a b : ℤ, 7*(x+y) = a^11 ∧ H x y = 7*b^11)) := by
  have hxy := coprime_xy hg he
  refine ⟨hxy, ?_⟩
  have hf := (factor x y).trans he
  by_cases hz : (7 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (seven_dvd_sum he hz)
    have hp : 7*(x+y)*k = z^11 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := F511Arithmetic.eleventh_of_product hc hp
    obtain ⟨b, hb⟩ := F511Arithmetic.eleventh_of_product hc.symm ((mul_comm _ _).trans hp)
    exact Or.inr ⟨hz, a, b, ha, hk.trans (congrArg (7 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := F511Arithmetic.eleventh_of_product hc hf
    obtain ⟨b, hb⟩ := F511Arithmetic.eleventh_of_product hc.symm ((mul_comm _ _).trans hf)
    exact Or.inl ⟨hz, a, b, ha, hb⟩

end F711

/- The real cubic field, following the Eisenstein construction in
   Anon16Fermat5p37.Part4Real with the conductor changed to seven. -/
noncomputable section
namespace F711
open Polynomial

def fZ : ℤ[X] := X^3 - 7*X^2 + 14*X - 7
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 3 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 3 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^3 - 7*X^2 + 14*X - 7 := by
  unfold f fZ
  simp

theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  have h7 : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime h7)
  · rw [fZ_mon.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add, coeff_sub, coeff_mul_X_pow,
      coeff_mul_X, coeff_X_pow, coeff_X]
  · rw [← natDegree_pos_iff_degree_pos, fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
def t : K := 2 - AdjoinRoot.root f

theorem degree : Module.finrank ℚ K = 3 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem cubic : t^3 + t^2 - 2*t - 1 = 0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X] at h
  unfold t
  linear_combination -h

theorem t_int : IsIntegral ℤ t := by
  refine ⟨X^3 + X^2 - 2*X - 1, by monicity!, ?_⟩
  simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_ofNat, eval₂_pow, eval₂_X,
    eval₂_one] using cubic

theorem linInd (a b c : ℤ) (h : (a : K) + (b : K)*t + (c : K)*t^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let g : ℚ[X] := (a : ℚ[X]) + (b : ℚ[X])*(2-X) + (c : ℚ[X])*(2-X)^2
  have hg : AdjoinRoot.mk f g = 0 := by
    simpa only [g, map_add, map_mul, map_sub, map_ofNat, map_intCast, map_pow,
      AdjoinRoot.mk_X, t] using h
  have gz : g = 0 := by
    by_contra hn
    have hd := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hg) hn
    have hb : g.natDegree ≤ 2 := by unfold g; compute_degree!
    rw [f_deg] at hd
    omega
  have ha := congrArg (eval 2) gz
  have hp := congrArg (eval 1) gz
  have hm := congrArg (eval 3) gz
  norm_num [g] at ha hp hm
  rw [ha, Int.cast_zero] at hp hm
  have hb : (b : ℚ) = 0 := by linarith
  have hc : (c : ℚ) = 0 := by linarith
  exact ⟨ha, by exact_mod_cast hb, by exact_mod_cast hc⟩

end F711
end

noncomputable section
namespace F711

def t₂ : K := t^2 - 2
def t₃ : K := 1 - t - t^2
def Q (r : K) (x y : ℤ) : K := (x : K)^2 + r*x*y + (y : K)^2
def U (r : K) (i j : ℕ) : K := (2+r)^i * (r^2)^j
def OnC (X Y : K) : Prop := Y^2 = 1 + 4*(t^2+3*t+2)*X^11
def OnD (X Y : K) : Prop := 7*Y^2 = 7*196*X^11 - (4*t^2+12*t+9)
def OnD4 (X Y : K) : Prop := Y^2 = 1 - 4*(20*t^2+11*t-45)*X^11
def Disc (w : K) : Prop :=
  ∃ b : ℤ, ¬ (7 : ℤ) ∣ b ∧ ∃ u v r : ℤ, (b : K)*w = (2-t)*((u : K) + v*t + r*t^2)

set_option maxHeartbeats 800000 in
theorem prodQ (x y : ℤ) : Q t x y * Q t₂ x y * Q t₃ x y = (H x y : K) := by
  unfold Q t₂ t₃ H
  push_cast
  linear_combination (-(x^2+y^2)*(x*y)^2*t - (x*y)^3*t^2 + (x*y)^3 : K) * cubic

theorem sevenH {x y : ℤ} (hs : ¬ (7 : ℤ) ∣ x+y) : ¬ (7 : ℤ) ∣ H x y := by
  intro hh
  apply hs
  apply prime_seven.dvd_of_dvd_pow (n := 6)
  have h : (x+y)^6 = H x y + 7*(x^5*y + 2*x^4*y^2 + 3*x^3*y^3 + 2*x^2*y^4 + x*y^5) := by
    unfold H
    ring
  rw [h]
  exact dvd_add hh (dvd_mul_right _ _)

end F711
end

namespace F711

private abbrev F := ZMod 463
private abbrev pairOK (u r s : F) : Prop :=
  u + r = 0 ∨ u + s = 0 ∨ (u + r)^42 = (u + s)^42

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem ratios (u : F)
    (ha : pairOK u 34 286) (hb : pairOK u 118 412) (hc : pairOK u 230 308) :
    u = 0 ∨ u = 1 ∨ u = -1 := by
  revert u
  decide +kernel

private def unitValue (d : ℕ) (i j : Fin 11) (r : F) : F :=
  ((if d=7 then 1-r else 1)*(1+r)^i.val*(1+r^2)^j.val)^42

private abbrev allowed (d : ℕ) (i j : Fin 11) : Prop :=
  (i.val=0 ∧ j.val=0) ∨ (d=1 ∧ i.val=3 ∧ j.val=7)

private abbrev matchesAt (a b : F) (d : ℕ) (i j : Fin 11) : Prop :=
  (a + 34*b = 0 ∨ a + 118*b = 0 ∨ a + 230*b = 0) ∨
  (unitValue d i j 34 * (a + 118*b)^42 = unitValue d i j 118 * (a + 34*b)^42 ∧
   unitValue d i j 34 * (a + 230*b)^42 = unitValue d i j 230 * (a + 34*b)^42 ∧
   (unitValue d i j 34 * ((d:F)*(a+b))^42 = 0 ∨
    unitValue d i j 34 * ((d:F)*(a+b))^42 = (a + 34*b)^42))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem finalTable (d : ℕ) (i j : Fin 11) (hd : d=1 ∨ d=7)
    (hm : matchesAt 1 0 d i j ∨ matchesAt 0 1 d i j ∨
      matchesAt 1 1 d i j ∨ matchesAt (-1) 1 d i j) : allowed d i j := by
  rcases hd with rfl|rfl <;> revert i j <;> decide +kernel

private theorem unitValue_eq (d : ℕ) (i j : Fin 11) (r s : F)
    (ha : (1-r)^42 = (1-s)^42) (hb : (1+r)^42 = (1+s)^42)
    (hc : (1+r^2)^42 = (1+s^2)^42) :
    unitValue d i j r = unitValue d i j s := by
  have hpow (v : F) (k : ℕ) : (v^k)^42 = (v^42)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have he : (if d=7 then 1-r else (1 : F))^42 = (if d=7 then 1-s else (1 : F))^42 := by
    split
    · exact ha
    · rfl
  have hu (u : F) : unitValue d i j u =
      (if d=7 then 1-u else (1 : F))^42 * ((1+u)^42)^i.val * ((1+u^2)^42)^j.val := by
    unfold unitValue
    rw [mul_pow, mul_pow, hpow _ i.val, hpow _ j.val]
  rw [hu r, hu s, he, hb, hc]

local instance : Fact (Nat.Prime 463) := ⟨by norm_num⟩

set_option maxHeartbeats 1200000 in
theorem sieve (x y : ZMod 463) (d : ℕ) (i j : Fin 11) (hd : d = 1 ∨ d = 7)
    (hn : x ≠ 0 ∨ y ≠ 0)
    (hs : ((d : ZMod 463)*(x+y))^42 = 0 ∨ ((d : ZMod 463)*(x+y))^42 = 1)
    (hr : ∀ r : ZMod 463, r^7=1 → r≠1 → x+r*y=0 ∨
      (x+r*y)^42 = ((if d=7 then 1-r else 1)*(1+r)^i.val*(1+r^2)^j.val)^42) :
    (i.val=0 ∧ j.val=0) ∨ (d=1 ∧ i.val=3 ∧ j.val=7) := by
  have hp : ∃ a b z : F, z ≠ 0 ∧ x = a*z ∧ y = b*z ∧
      ((a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=1) ∨ (a= -1 ∧ b=1)) := by
    by_cases hy : y = 0
    · exact ⟨1, 0, x, hn.resolve_right (not_not.mpr hy), (one_mul x).symm,
        by rw [zero_mul, hy], Or.inl ⟨rfl,rfl⟩⟩
    let u := x/y
    have hx : u*y=x := div_mul_cancel₀ _ hy
    have hpair (r s : F) (hr7 : r^7=1) (hr1 : r≠1) (hs7 : s^7=1) (hs1 : s≠1)
        (he : unitValue d i j r = unitValue d i j s) : pairOK u r s := by
      have hr' : (u + r)*y = x+r*y := by rw [add_mul, hx]
      have hs' : (u + s)*y = x+s*y := by rw [add_mul, hx]
      rcases hr r hr7 hr1 with hz|h
      · exact Or.inl ((mul_eq_zero.mp (hr'.trans hz)).resolve_right hy)
      rcases hr s hs7 hs1 with hz|h'
      · exact Or.inr (Or.inl ((mul_eq_zero.mp (hs'.trans hz)).resolve_right hy))
      refine Or.inr (Or.inr (mul_right_cancel₀ (pow_ne_zero 42 hy) ?_))
      rw [← mul_pow, ← mul_pow, hr', hs']
      exact h.trans (he.trans h'.symm)
    have h := ratios u
      (hpair 34 286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (unitValue_eq d i j 34 286 (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (hpair 118 412 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (unitValue_eq d i j 118 412 (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (hpair 230 308 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (unitValue_eq d i j 230 308 (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    refine ⟨u,1,y,hy,hx.symm,(one_mul _).symm,Or.inr ?_⟩
    rcases h with h|h|h
    · exact Or.inl ⟨h,rfl⟩
    · exact Or.inr (Or.inl ⟨h,rfl⟩)
    · exact Or.inr (Or.inr ⟨h,rfl⟩)
  obtain ⟨a,b,z,hz,hx,hy,hab⟩ := hp
  have hunit (r : F) (hr7 : r^7=1) (hr1 : r ≠ 1) :
      a+r*b=0 ∨ unitValue d i j r = (a+r*b)^42 * z^42 := by
    have he : x+r*y=(a+r*b)*z := by rw [hx,hy,add_mul,mul_assoc]
    have h := hr r hr7 hr1
    rw [he,mul_pow] at h
    exact h.imp (fun e => (mul_eq_zero.mp e).resolve_right hz) Eq.symm
  have hm : matchesAt a b d i j := by
    rcases hunit 34 (by decide +kernel) (by decide +kernel) with h|h
    · exact Or.inl (Or.inl h)
    rcases hunit 118 (by decide +kernel) (by decide +kernel) with h'|h'
    · exact Or.inl (Or.inr (Or.inl h'))
    rcases hunit 230 (by decide +kernel) (by decide +kernel) with h''|h''
    · exact Or.inl (Or.inr (Or.inr h''))
    have cross {A B X Y : F} (ha : A = X*z^42) (hb : B = Y*z^42) :
        A * Y = B * X := by
      subst A B
      ac_rfl
    refine Or.inr ⟨cross h h', cross h h'', ?_⟩
    rw [hx,hy, ← add_mul, ← mul_assoc, mul_pow, mul_comm] at hs
    rw [h,mul_assoc]
    rcases hs with h0|h1
    · exact Or.inl (by rw [h0,mul_zero])
    · exact Or.inr (by rw [h1,mul_one])
  apply finalTable d i j hd
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hm
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl hm))
  · exact Or.inr (Or.inr (Or.inr hm))

end F711

noncomputable section
namespace F711

def Phi {A : Type} [CommRing A] (r : A) : A := r^6+r^5+r^4+r^3+r^2+r+1

/-- The same two exponents must work under every specialization of the seventh root. -/
def Expansion (x y : ℤ) (d : ℕ) (i j : Fin 11) : Prop :=
  ∀ (A : Type) [CommRing A] (r : A), Phi r = 0 →
    ∃ w : A, (x : A)+r*y = (if d=7 then 1-r else 1)*(1+r)^i.val*(1+r^2)^j.val*w^11

private abbrev B (s : K) := QuadraticAlgebra K (-1) s
private def rootB (s : K) : B s := ⟨0,1⟩

set_option maxHeartbeats 900000 in
private theorem rootPhi (s : K) (h : s^3+s^2-2*s-1=0) : Phi (rootB s) = 0 := by
  apply QuadraticAlgebra.ext
  · simp [Phi, rootB, pow_succ, QuadraticAlgebra.re_one]
    linear_combination -s*h
  · simp [Phi, rootB, pow_succ, QuadraticAlgebra.im_one]
    linear_combination (s^2-1)*h

theorem Expansion.norm {x y : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (s : K) (h : s^3+s^2-2*s-1=0) :
    ∃ g : K, Q s x y = (if d=7 then 2-s else 1)*U s i.val j.val*g^11 := by
  obtain ⟨w,hw⟩ := he (B s) (rootB s) (rootPhi s h)
  refine ⟨w.norm, ?_⟩
  have hx := congrArg QuadraticAlgebra.norm hw
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow] at hx
  have hQ : QuadraticAlgebra.norm ((x : B s)+rootB s*(y : B s)) = Q s x y := by
    simp [QuadraticAlgebra.norm_def, rootB, Q, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast]
    ring
  have hU : QuadraticAlgebra.norm (1+rootB s) = 2+s := by
    simp [QuadraticAlgebra.norm_def, rootB, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  have hV : QuadraticAlgebra.norm (1+rootB s^2) = s^2 := by
    simp [QuadraticAlgebra.norm_def, rootB, pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hd : QuadraticAlgebra.norm (if d=7 then 1-rootB s else 1) =
      (if d=7 then 2-s else 1) := by
    split
    · simp [QuadraticAlgebra.norm_def, rootB, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      ring
    · exact map_one _
  rw [hQ,hU,hV,hd,mul_assoc (if d=7 then 2-s else 1)] at hx
  exact hx

theorem cubic₂ : t₂^3+t₂^2-2*t₂-1 = 0 := by
  unfold t₂
  linear_combination (t^3-t^2-2*t+1)*cubic

theorem cubic₃ : t₃^3+t₃^2-2*t₃-1 = 0 := by
  unfold t₃
  linear_combination (-t^3-2*t^2+t+1)*cubic

set_option maxRecDepth 4000 in
theorem Expansion.restrict {x y a : ℤ} {d : ℕ} {i j : Fin 11} (he : Expansion x y d i j)
    (hd : d = 1 ∨ d = 7) (hc : IsCoprime x y) (ha : (d : ℤ)*(x+y) = a^11) :
    (i.val=0 ∧ j.val=0) ∨ (d=1 ∧ i.val=3 ∧ j.val=7) := by
  have : Fact (Nat.Prime 463) := ⟨by decide⟩
  have pow (u : ZMod 463) (hu : u ≠ 0) : (u^11)^42 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hu
  apply sieve (x : ZMod 463) y d i j hd
  · by_contra! hz
    obtain ⟨m,n,hm⟩ := hc
    have eq : (m : ZMod 463)*x + n*y = 1 := by
      simpa using congrArg (Int.castRingHom (ZMod 463)) hm
    simp [hz.1,hz.2] at eq
  · have eq : (d : ZMod 463)*(x+y) = (a : ZMod 463)^11 := by
      simpa using congrArg (Int.castRingHom (ZMod 463)) ha
    rw [eq]
    by_cases h : (a : ZMod 463) = 0
    · left; simp [h]
    · exact Or.inr (pow _ h)
  · intro r hr hn
    have hphi : Phi r = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
      unfold Phi
      linear_combination hr
    obtain ⟨w,hw⟩ := he (ZMod 463) r hphi
    rw [hw]
    by_cases h : w = 0
    · left; simp [h]
    · right; rw [mul_pow, pow _ h, mul_one]

end F711
end

noncomputable section
namespace F711
open Polynomial

abbrev PhiZ := Phi (X : ℤ[X])
abbrev E := AdjoinRoot PhiZ
def zeta : E := AdjoinRoot.root PhiZ

def PowerExtraction : Prop :=
  ∀ (x y b : ℤ) (d : ℕ), (d = 1 ∨ d = 7) → IsCoprime x y →
    H x y = (d : ℤ)*b^11 → ¬ (7 : ℤ) ∣ b →
    ∃ (u : Eˣ) (w : E), (x : E) + zeta*y =
      (if d=7 then 1-zeta else 1) * (u : E) * w^11

def UnitCoverage : Prop :=
  ∀ u : Eˣ, ∃ (i j : Fin 11) (v : E),
    (u : E) = (1+zeta)^i.val*(1+zeta^2)^j.val*v^11

theorem expand {x y b : ℤ} {d : ℕ} (hp : PowerExtraction) (hu : UnitCoverage)
    (hd : d = 1 ∨ d = 7) (hc : IsCoprime x y)
    (hb : H x y = (d : ℤ)*b^11) (h7 : ¬ (7 : ℤ) ∣ b) :
    ∃ i j : Fin 11, Expansion x y d i j := by
  obtain ⟨u,w,hw⟩ := hp x y b d hd hc hb h7
  obtain ⟨i,j,v,hv⟩ := hu u
  refine ⟨i,j,?_⟩
  intro A inst r hr
  have h : PhiZ.eval₂ (Int.castRingHom A) r = 0 := by
    simpa [PhiZ, Phi, eval₂_add, eval₂_pow] using hr
  let ρ : E →+* A := AdjoinRoot.lift (Int.castRingHom A) r h
  have hz : ρ zeta = r := AdjoinRoot.lift_root _
  refine ⟨ρ v * ρ w, ?_⟩
  rw [hv] at hw
  have he := congrArg ρ hw
  simp only [map_add,map_sub,map_mul,map_pow,map_intCast,map_one,apply_ite ρ,hz] at he
  rw [he]
  ring

theorem seven_free {x y b : ℤ} (hc : IsCoprime x y) (hs : (7 : ℤ) ∣ x+y)
    (hb : H x y = 7*b^11) : ¬ (7 : ℤ) ∣ b := by
  obtain ⟨k,hk,hc'⟩ := rebalance hc hs
  have he : k = b^11 := mul_left_cancel₀ (by decide : (7 : ℤ) ≠ 0) (hk.symm.trans hb)
  intro hd
  exact prime_seven.not_isUnit (hc'.isUnit_of_dvd' (dvd_mul_right _ _) (he ▸ dvd_pow hd (by decide)))

end F711
end
