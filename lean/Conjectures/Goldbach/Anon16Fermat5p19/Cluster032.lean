import Conjectures.Goldbach.Anon16Fermat5p19.Cluster028
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField Module
local instance hirForNineDyadic : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

abbrev F512 := AdjoinRoot (fZ.map two)
local instance h2ir : Fact (Irreducible (fZ.map two)) := ⟨irreducible_two⟩
local instance f512module : Module.Finite (ZMod 2) F512 :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).basis
local instance f512fin : Finite F512 := Module.finite_of_finite (ZMod 2)
local instance f512type : Fintype F512 := Fintype.ofFinite _

theorem card512 : Fintype.card F512 = 512 := by
  have he : finrank (ZMod 2) F512 = 9 :=
    (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim (fZ_monic.map two).ne_zero).trans
       ((fZ_monic.natDegree_map two).trans fZ_deg))
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,he]; decide

theorem cardO2 : Nat.card O2 = 512 := by
  letI : Infinite O := Infinite.of_injective (Nat.cast : ℕ → O) Nat.cast_injective
  have h := Ideal.absNorm_span_singleton (2:O)
  have he : Algebra.norm ℤ (2:O) = 2^9 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,Fermat519.RealNine.degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 2
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,he] at h
  exact h

local instance ofinite : Finite O2 := Nat.finite_of_card_ne_zero (by rw [cardO2]; decide)
local instance otype : Fintype O2 := Fintype.ofFinite _
local instance ontriv : Nontrivial O2 :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,cardO2]; decide)

theorem res2_eq_zero {x : O} : res2 x = 0 ↔ 2 ∣ x := by
  rw [res2,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

local instance charTwo : CharP O2 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_ofNat,← map_ofNat res2 2,res2_eq_zero]

def castTwo := ZMod.castHom (dvd_refl 2) O2

theorem res2_aeval (p : ℤ[X]) :
    (p.map two).eval₂ castTwo (res2 beta) = res2 (aeval beta p) := by
  rw [aeval_def,hom_eval₂,eval₂_map,RingHom.ext_int (castTwo.comp two)
    (res2.comp (algebraMap ℤ O))]

theorem beta_root : aeval beta fZ = 0 := by
  simp only [fZ,map_add,map_mul,map_pow,map_ofNat,aeval_X]
  apply Subtype.ext
  exact B_eq

theorem reduced_root : (fZ.map two).eval₂ castTwo (res2 beta) = 0 := by
  rw [res2_aeval,beta_root,map_zero]

def toO2 : F512 →+* O2 := AdjoinRoot.lift castTwo (res2 beta) reduced_root

theorem toO2_bij : Function.Bijective toO2 :=
  (Fintype.bijective_iff_injective_and_card toO2).mpr
  ⟨toO2.injective,by rw [card512,← Nat.card_eq_fintype_card,cardO2]⟩

theorem two_prime : Prime (2:O) := by
  have e := RingEquiv.ofBijective toO2 toO2_bij
  rw [← Ideal.span_singleton_prime (by norm_num : (2:O) ≠ 0),
    ← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain e.symm e.symm.injective

set_option maxRecDepth 2100 in
theorem res2_pow511 {x : O} (hx : ¬2 ∣ x) : res2 x ^ 511 = 1 := by
  obtain ⟨a,ha⟩ := toO2_bij.2 (res2 x)
  have hne : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact hx (res2_eq_zero.mp ha.symm)
  have h := FiniteField.pow_card_sub_one_eq_one a hne
  rw [card512] at h
  rw [← ha,←map_pow,show a^511=1 from h,map_one]

theorem four_eq : (4:O4) = 0 := by
  rw [← map_ofNat res4 4,res4,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem two_ne : (2:O4) ≠ 0 := by
  intro h
  rw [← map_ofNat res4 2,res4,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h
  obtain ⟨y,hy⟩ := h
  have he : 2*y = (1:O) := by
    apply mul_left_cancel₀ (by norm_num : (2:O) ≠ 0)
    linear_combination -hy
  exact two_prime.not_isUnit (isUnit_of_dvd_one ⟨y,he.symm⟩)

theorem res4_pow1022 {x : O} (hx : ¬2 ∣ x) : (res4 x)^1022=1 := by
  have hh := res2_pow511 hx
  rw [←map_pow,←map_one res2,res2,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hh
  obtain ⟨y,hy⟩ := hh
  rw [←map_pow,←map_one res4,res4,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  exact ⟨y+y^2,by linear_combination (x^511+1+2*y)*hy⟩

theorem eval_odd {U : ℤ[X]} (hu : U.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hd : U.natDegree < 9) : ¬ 2 ∣ aeval beta U := by
  intro h
  have hz : toO2 (AdjoinRoot.mk _ (U.map two)) = 0 := by
    rw [toO2,AdjoinRoot.lift_mk,res2_aeval,res2_eq_zero]; exact h
  have hdv := AdjoinRoot.mk_eq_zero.mp (toO2.injective (hz.trans (map_zero toO2).symm))
  have hle := natDegree_le_of_dvd hdv hu
  rw [fZ_monic.natDegree_map,fZ_deg] at hle
  exact (not_lt.mpr hle) (lt_of_le_of_lt natDegree_map_le hd)

theorem res4_eval_pow1022 {U : ℤ[X]} (hu : U.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hd : U.natDegree < 9) : (res4 (aeval beta U))^1022=1 :=
  res4_pow1022 (eval_odd hu hd)

end Fermat519.RealNine
end
end

section
/-!
A conditional reduction with both rational-point endpoints explicit.
Adapted from our verified (5,5,11) arithmetic front end.
Mathematical source: Dahmen–Siksek, arXiv:1309.4030, lemmas 3.1 and 3.10.
-/

namespace F519Arithmetic

def H (x y : ℤ) : ℤ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

theorem factor (x y : ℤ) : (x + y) * H x y = x^5 + y^5 := by
  unfold H
  ring

theorem curve (x y : ℤ) : 5*(x^2+y^2)^2 = 4*H x y + (x+y)^4 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^19) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz19 : (p : ℤ) ∣ z^19 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz19
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem coprime_sum_y (hxy : IsCoprime x y) : IsCoprime (x+y) y := by
  simpa only [mul_one] using hxy.add_mul_left_left 1

theorem common_dvd_five (hxy : IsCoprime x y) {d : ℤ}
    (hs : d ∣ x+y) (hh : d ∣ H x y) : d ∣ 5 := by
  have hdy : IsCoprime d (y^4) :=
    ((coprime_sum_y hxy).of_isCoprime_of_dvd_left hs).pow_right
  apply hdy.dvd_of_dvd_mul_right
  have h : H x y - (x+y)*(x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3) = 5*y^4 := by
    unfold H
    ring
  rw [← h]
  exact dvd_sub hh (dvd_mul_of_dvd_left hs _)

theorem prime_five : Prime (5 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

theorem five_dvd_sum (he : x^5+y^5 = z^19) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
  have hp : (5 : ℤ) ∣ (x+y)*H x y := by
    rw [factor, he]
    exact dvd_pow hz (by decide)
  rcases prime_five.dvd_or_dvd hp with hs|hh
  · exact hs
  · apply prime_five.dvd_of_dvd_pow (n := 4)
    have h : (x+y)^4 = H x y + 5*(x^3*y + x^2*y^2 + x*y^3) := by
      unfold H
      ring
    rw [h]
    exact dvd_add hh (dvd_mul_right _ _)

private theorem coprime_of_common_five {u v : ℤ} (h : ¬ (5 : ℤ) ∣ u ∨ ¬ (5 : ℤ) ∣ v)
    (hd : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ 5) : IsCoprime u v := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hu := Int.gcd_dvd_left u v
  have hv := Int.gcd_dvd_right u v
  have hd5 : u.gcd v ∣ 5 := Int.natCast_dvd_ofNat.mp (hd _ hu hv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5 with he|he
  · exact he
  · rw [he] at hu hv
    exact False.elim (h.elim (fun h' => h' hu) (fun h' => h' hv))

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^19)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 19)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem rebalance (hxy : IsCoprime x y) (hs : (5 : ℤ) ∣ x+y) :
    ∃ k : ℤ, H x y = 5*k ∧ IsCoprime (5*(x+y)) k := by
  have hy : ¬ (5 : ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hxy).isUnit_of_dvd' hs h)
  obtain ⟨t, ht⟩ := hs
  let w := t * (25*t^3 - 25*t^2*y + 10*t*y^2 - 2*y^3)
  let k := y^4 + 5*w
  have hk : H x y = 5*k := by
    have hx : x = 5*t-y := by omega
    dsimp only [H, k, w]
    rw [hx]
    ring
  have hk5 : ¬ (5 : ℤ) ∣ k := by
    intro h
    have hy4 : (5 : ℤ) ∣ y^4 := by
      have hi : k - 5*w = y^4 := by dsimp only [k]; ring
      rw [← hi]
      exact dvd_sub h (dvd_mul_right _ _)
    exact hy (prime_five.dvd_of_dvd_pow hy4)
  refine ⟨k, hk, (prime_five.coprime_iff_not_dvd.mpr hk5).mul_left ?_⟩
  apply coprime_of_common_five (Or.inr hk5)
  intro d hds hdk
  apply common_dvd_five hxy hds
  rw [hk]
  exact dvd_mul_of_dvd_right hdk _

theorem nineteenth_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^19) : ∃ a : ℤ, u = a^19 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^19 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^19) (b^19)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 19 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 19 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^19) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^19 ∧ H x y = b^19) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^19 ∧ H x y = 5*b^19) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^19 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := nineteenth_of_product hc hp
    obtain ⟨b, hb⟩ := nineteenth_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := nineteenth_of_product hc hf
    obtain ⟨b, hb⟩ := nineteenth_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, coprime_roots hc, ha, hb⟩

end F519Arithmetic

namespace Fermat519

def H5 (x y : ℚ) : ℚ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem h5_id (x y : ℚ) : 5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 19) (hh : H5 x y = b ^ 19) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 38) ^ 2 = 20 * (b / a ^ 4) ^ 19 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h

theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x + y) = a ^ 19) (hh : H5 x y = 5 * b ^ 19) :
    ((5 : ℚ) ^ 19 * (x ^ 2 + y ^ 2) / a ^ 38) ^ 2 =
      4 * (25 * b / a ^ 4) ^ 19 + (5 : ℚ) ^ 33 := by
  have hs' : x + y = a ^ 19 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ) ^ 37 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 19) (hh : H5 x y = b ^ 19) :
    b / a ^ 4 ≠ 1 := by
  intro hb
  have hb' : b = a ^ 4 := by
    simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hb
  have hi := h5_id x y
  rw [hh, hb', hs] at hi
  have he : (x ^ 2 + y ^ 2) ^ 2 = ((x + y) ^ 2) ^ 2 := by
    rw [hs]
    linear_combination hi / 5
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have heq : x ^ 2 + y ^ 2 = (x + y) ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x + y)])
  exact hxy (by nlinarith [heq])

abbrev C19Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 19 + 5 → u = 1

abbrev D19AffineEmpty : Prop :=
  ∀ u v : ℚ, v ^ 2 ≠ 4 * u ^ 19 + 5 ^ 33

theorem H5_cast (x y : ℤ) :
    H5 (x : ℚ) (y : ℚ) = (F519Arithmetic.H x y : ℚ) := by
  simp [H5, F519Arithmetic.H]

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^19) : x+y ≠ 0 := by
  have h : (x+y) * F519Arithmetic.H x y ≠ 0 := by
    rw [F519Arithmetic.factor, he]
    exact pow_ne_zero 19 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^19

theorem from_D19 (hD : D19AffineEmpty) : NoRamified := by
  intro x y z hg hn h5 he
  rcases F519Arithmetic.split hg he with hu | ⟨_, a, b, _, ha, hb⟩
  · exact hu.1 h5
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
    exact sum_ne_zero hn he ha
  have hbQ : H5 (x:ℚ) (y:ℚ) = 5 * (b:ℚ)^19 := by
    rw [H5_cast]
    exact_mod_cast hb
  exact hD _ _ (ramified_map (a := (a:ℚ)) (by exact_mod_cast ha0) (by exact_mod_cast ha) hbQ)

theorem from_C19_and_branch (hC : C19Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^19) := by
  intro x y z hg hn he
  rcases F519Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^19 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^19 := by exact_mod_cast ha
    exact unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

theorem from_curve_classification (hC : C19Affine) (hD : D19AffineEmpty) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^19) :=
  from_C19_and_branch hC (from_D19 hD)

end Fermat519
end
