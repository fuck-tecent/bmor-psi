import Conjectures.Goldbach.Anon16Fermat5p37.Part3Lucas

namespace F537Real

local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

/-- The reciprocal of the real cyclotomic parameter in either residue field. -/
def v (s : ℕ) (i : Fin 18) : ZMod 149 :=
  (2-16^(s*(i.val+1))-(16^(s*(i.val+1)))⁻¹)⁻¹

set_option maxHeartbeats 3500000 in
theorem nonconstant (k : Fin 18) :
    ∃ i l : Fin 18, i ≠ k ∧ l ≠ k ∧ ((v 2 i - v 2 k) / (v 2 l - v 2 k))^4 ≠ 1 := by
  revert k
  decide +kernel

set_option maxHeartbeats 3500000 in
theorem nonconstant_first (j : Fin 18) :
    ∃ i l : Fin 18, i ≠ j ∧ l ≠ j ∧ ((v 1 i - v 1 j) / (v 1 l - v 1 j))^28 ≠ 1 := by
  revert j
  decide +kernel

set_option maxHeartbeats 3500000 in
theorem mismatch (j k : Fin 18) :
    ∃ i l : Fin 18, i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧
      ((v 2 i - v 2 k) / (v 2 l - v 2 k))^4 ≠ ((v 1 i - v 1 j) / (v 1 l - v 1 j))^28 := by
  revert j k
  decide +kernel

end F537Real
/- Adapted from kkkkkkyle, Anon16Fermat5p13 BField and BRam (01d27d29b).
This real cyclotomic field requires a second unit test at 149. -/

noncomputable section
namespace F537Real
open Polynomial NumberField Module
open scoped NumberField

def fZ : ℤ[X] := X^18-37*X^17+629*X^16-6512*X^15+45880*X^14-232841*X^13+878787*X^12-2510820*X^11+5476185*X^10-9126975*X^9+11560835*X^8-10994920*X^7+7696444*X^6-3848222*X^5+1314610*X^4-286824*X^3+35853*X^2-2109*X+37
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 18 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 18 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^18-37*X^17+629*X^16-6512*X^15+45880*X^14-232841*X^13+878787*X^12-2510820*X^11+5476185*X^10-9126975*X^9+11560835*X^8-10994920*X^7+7696444*X^6-3848222*X^5+1314610*X^4-286824*X^3+35853*X^2-2109*X+37 := by
  unfold f fZ
  simp

theorem p37 : Prime (37:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)

set_option maxHeartbeats 3000000 in
theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p37)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
abbrev R := 𝓞 K
def L : K := AdjoinRoot.root f
theorem degree : finrank ℚ K = 18 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem L_eq : L^18-37*L^17+629*L^16-6512*L^15+45880*L^14-232841*L^13+878787*L^12-2510820*L^11+5476185*L^10-9126975*L^9+11560835*L^8-10994920*L^7+7696444*L^6-3848222*L^5+1314610*L^4-286824*L^3+35853*L^2-2109*L+37=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

def lam : R := ⟨L,L_int⟩
theorem lam_eq : lam^18-37*lam^17+629*lam^16-6512*lam^15+45880*lam^14-232841*lam^13+878787*lam^12-2510820*lam^11+5476185*lam^10-9126975*lam^9+11560835*lam^8-10994920*lam^7+7696444*lam^6-3848222*lam^5+1314610*lam^4-286824*lam^3+35853*lam^2-2109*lam+37=0 := by
  apply Subtype.ext
  exact L_eq


theorem lam_ramified : Associated (lam^18) (37:R) := by
  let u := lam^17-17*lam^16+176*lam^15-1240*lam^14+6293*lam^13-23751*lam^12+67860*lam^11-148005*lam^10+246675*lam^9-312455*lam^8+297160*lam^7-208012*lam^6+104006*lam^5-35530*lam^4+7752*lam^3-969*lam^2+57*lam-1
  have e : lam^18=37*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨lam^16-17*lam^15+176*lam^14-1240*lam^13+6293*lam^12-23751*lam^11+67860*lam^10-148005*lam^9+246675*lam^8-312455*lam^7+297160*lam^6-208012*lam^5+104006*lam^4-35530*lam^3+7752*lam^2-969*lam+57,-1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^18 := ⟨37,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (37:R) (lam^18) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 37 := by
  apply Nat.pow_left_injective (by decide : (18:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 37

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 37)).irreducible


local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

/-- Label the two places by the images 16 and 16² of a primitive root.
The coefficients are λ₁/λᵢ, with λᵢ = 2 − ζⁱ − ζ⁻ⁱ, indexed starting at zero. -/
structure Places where
  r : R →+* ZMod 149
  s : R →+* ZMod 149
  rL : r lam = 2-16-(16:ZMod 149)⁻¹
  sL : s lam = 2-16^2-((16:ZMod 149)^2)⁻¹

def Primary (e : R) : Prop := IsUnit e ∧ ∃ n : ℤ, (37:R) ∣ e-n

def Supported (m : R) : Prop := ∃ n : ℕ, m ∣ (5*lam)^n
def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^37) (x*m)

structure Datum (P : Places) (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : (5:R) ∣ q
  ram : lam^19 ∣ q
  prod : Almost (q*H b (a*q^2))
  first : P.r (q*H b (a*q^2)) = 0
  second : P.s (q*H b (a*q^2)) = 0

/-- Factor H into its 18 linear factors. Divide each by its λᵢ before
extracting powers. Coprimality away from 5 and λ suffices. -/
structure Factors (P : Places) (q b a : R) where
  d : R
  eqn : lam*d = a*q^2
  aq : Almost q
  F : Fin 18 → R
  X : Fin 18 → R
  E : Fin 18 → Rˣ
  extract : ∀ i, F i = X i ^ 37 * ↑(E i)
  primary : ∀ i j, Primary (↑(E i / E j) : R)
  diff : Associated d (F 0 - F 1)
  cop : IsCoprime (F 0) (F 1)
  row1 : ∀ i, P.r (F i) = P.r b + P.r (a*q^2) * v 1 i
  row2 : ∀ i, P.s (F i) = P.s b + P.s (a*q^2) * v 2 i
  prod : H b (a*q^2) = 37 * ∏ i, F i

theorem Supported.mul {m t : R} (hm : Supported m) (ht : Supported t) :
    Supported (m*t) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := ht
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

theorem Supported.pow {m : R} (hm : Supported m) (n : ℕ) : Supported (m^n) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi _⟩

theorem support_lam : Supported lam := ⟨1,by rw [pow_one]; exact dvd_mul_left _ _⟩
theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^36*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^36*m^2))=a^37*(q*m)^2 by
    linear_combination (a^36*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 37,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2



end F537Real
