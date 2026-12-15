import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

section
namespace F519Half
open Polynomial Module
noncomputable def fZ : ℤ[X] := X^9+75*19^2*X^8+1650*19^4*X^7+16500*19^6*X^6+89375*19^8*X^5+284375*19^10*X^4+546875*19^12*X^3+625000*19^14*X^2+390625*19^16*X+1953125*19^17
noncomputable def f : ℚ[X] := X^9+75*19^2*X^8+1650*19^4*X^7+16500*19^6*X^6+89375*19^8*X^5+284375*19^10*X^4+546875*19^12*X^3+625000*19^14*X^2+390625*19^16*X+1953125*19^17

theorem fZ_monic : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 9 := by unfold fZ; compute_degree!
theorem fZ_rat : fZ.map (Int.castRingHom ℚ) = f := by simp [fZ,f]
theorem f_monic : f.Monic := fZ_rat ▸ fZ_monic.map _
theorem f_deg : f.natDegree = 9 := by unfold f; compute_degree!

abbrev two := Int.castRingHom (ZMod 2)
abbrev four := Int.castRingHom (ZMod 4)

theorem fZ_mod_two : fZ.map two = X^9+X^8+X^5+X^4+X^3+X+1 := by
  have h75 : (75 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (75 : ZMod 2) = 1 by decide)
  have h19 : (19 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (19 : ZMod 2) = 1 by decide)
  have h1650 : (1650 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1650 : ZMod 2) = 0 by decide)
  have h16500 : (16500 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (16500 : ZMod 2) = 0 by decide)
  have h89375 : (89375 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (89375 : ZMod 2) = 1 by decide)
  have h284375 : (284375 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (284375 : ZMod 2) = 1 by decide)
  have h546875 : (546875 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (546875 : ZMod 2) = 1 by decide)
  have h625000 : (625000 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (625000 : ZMod 2) = 0 by decide)
  have h390625 : (390625 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (390625 : ZMod 2) = 1 by decide)
  have h1953125 : (1953125 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1953125 : ZMod 2) = 1 by decide)
  simp [fZ,h75,h19,h1650,h16500,h89375,h284375,h546875,h625000,h390625,h1953125]
theorem fZ_mod_four : fZ.map four = X^9-X^8+2*X^7-X^5-X^4-X^3+X-1 := by
  have h75 : (75 : (ZMod 4)[X]) = -1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (75 : ZMod 4) = -1 by decide)
  have h19 : (19 : (ZMod 4)[X]) = -1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (19 : ZMod 4) = -1 by decide)
  have h1650 : (1650 : (ZMod 4)[X]) = 2 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (1650 : ZMod 4) = 2 by decide)
  have h16500 : (16500 : (ZMod 4)[X]) = 0 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (16500 : ZMod 4) = 0 by decide)
  have h89375 : (89375 : (ZMod 4)[X]) = -1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (89375 : ZMod 4) = -1 by decide)
  have h284375 : (284375 : (ZMod 4)[X]) = -1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (284375 : ZMod 4) = -1 by decide)
  have h546875 : (546875 : (ZMod 4)[X]) = -1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (546875 : ZMod 4) = -1 by decide)
  have h625000 : (625000 : (ZMod 4)[X]) = 0 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (625000 : ZMod 4) = 0 by decide)
  have h390625 : (390625 : (ZMod 4)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (390625 : ZMod 4) = 1 by decide)
  have h1953125 : (1953125 : (ZMod 4)[X]) = 1 := by
    simpa only [map_ofNat,map_zero,map_one,map_neg] using
      congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (1953125 : ZMod 4) = 1 by decide)
  simp [fZ,h75,h19,h1650,h16500,h89375,h284375,h546875,h625000,h390625,h1953125]
  <;> ring

private theorem small_field {R:Type*} [Field R] (x:R) (h2 : (2:R)=0)
    (hf : x^9+x^8+x^5+x^4+x^3+x+1=0) {k:ℕ} (hl:1≤k) (hu:k≤4) (hx:x^(2^k)=x) : False := by
  apply one_ne_zero (α:=R)
  interval_cases k
  · norm_num at hx
    linear_combination (1)*hf + (x^7 + x^3 + x + 1)*hx + (-x^9 - x^5 - x^3)*h2
  · norm_num at hx
    linear_combination (1)*hf + (x^5 + x^4 + x^2 + 1)*hx + (-x^9 - x^8 - x^4)*h2
  · norm_num at hx
    linear_combination (x^4 + x^3 + 1)*hf + (x^5 + x^3 + 1)*hx + (-x^13 - x^12 - x^11 - x^9 - 2*x^8 - x^7 - x^5 - x^4 - x^3)*h2
  · norm_num at hx
    linear_combination (x^15 + x^8 + x^7 + x^4 + x^3 + x^2 + 1)*hf + (x^8 + x^7 + x^4 + x^3 + x^2 + x + 1)*hx + (-x^24 - x^23 - x^20 - x^19 - x^18 - x^17 - 2*x^16 - x^15 - x^13 - 2*x^12 - 2*x^11 - x^10 - x^9 - 2*x^8 - 2*x^7 - x^6 - x^5 - x^4 - x^3)*h2

theorem irreducible_two : Irreducible (fZ.map two) := by
  have hm := fZ_monic.map two
  have h9 : (fZ.map two).natDegree = 9 := (fZ_monic.natDegree_map two).trans fZ_deg
  have h1 : fZ.map two ≠ 1 := by intro h; rw [h,natDegree_one] at h9; contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt h1).mpr
  intro q hq hd hv
  rw [Finset.mem_Ioc,h9] at hd
  have hnu : ¬ IsUnit q := by
    intro hu
    have h := hq.eq_one_of_isUnit hu
    rw [h,natDegree_one] at hd;omega
  obtain ⟨r,hr,hi,hdiv⟩ := exists_monic_irreducible_factor q hnu
  have hl : 1 ≤ r.natDegree := by
    by_contra! e
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hr (by omega)]; exact isUnit_one)
  have hu : r.natDegree ≤ 4 := (natDegree_le_of_dvd hdiv hq.ne_zero).trans hd.2
  let R := AdjoinRoot r
  letI : Fact (Irreducible r) := ⟨hi⟩
  letI : Module.Finite (ZMod 2) R := Module.Finite.of_basis (AdjoinRoot.powerBasis hr.ne_zero).basis
  letI : Finite R := Module.finite_of_finite (ZMod 2)
  letI : Fintype R := Fintype.ofFinite _
  have hcard : Fintype.card R = 2^r.natDegree := by
    have hd' : finrank (ZMod 2) R = r.natDegree :=
      (AdjoinRoot.powerBasis hr.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hr.ne_zero)
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,hd']
  let z : R := AdjoinRoot.root r
  have h2 : (2:R) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of r) (show (2:ZMod 2)=0 by decide)
  have hf := AdjoinRoot.mk_eq_zero.mpr (hdiv.trans hv)
  rw [fZ_mod_two] at hf
  simp only [map_add,map_pow,map_one,AdjoinRoot.mk_X] at hf
  apply small_field z h2 hf hl hu
  rw [←hcard]
  exact FiniteField.pow_card z

theorem f_irreducible : Irreducible f := by
  rw [← fZ_rat,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive]
  apply fZ_monic.irreducible_iff_natDegree.mpr
  refine ⟨by intro e; have h := fZ_deg; rw [e,natDegree_one] at h; contradiction,?_⟩
  intro a b ha hb he
  have he' : a.map two * b.map two = fZ.map two := by rw [← Polynomial.map_mul,he]
  have h := ((fZ_monic.map two).irreducible_iff_natDegree.mp irreducible_two).2
    _ _ (ha.map two) (hb.map two) he'
  rwa [ha.natDegree_map,hb.natDegree_map] at h

end F519Half
end

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField Module
open scoped NumberField
local instance hir : Fact (Irreducible f) := ⟨f_irreducible⟩
abbrev K := AdjoinRoot f
abbrev O := 𝓞 K
def B : K := AdjoinRoot.root f

theorem degree : finrank ℚ K = 9 :=
  (AdjoinRoot.powerBasis f_monic.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_monic.ne_zero).trans f_deg)

theorem B_eq : B^9+75*19^2*B^8+1650*19^4*B^7+16500*19^6*B^6+89375*19^8*B^5+284375*19^10*B^4+546875*19^12*B^3+625000*19^14*B^2+390625*19^16*B+1953125*19^17 = 0 := by
  have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk f (X^9+75*19^2*X^8+1650*19^4*X^7+16500*19^6*X^6+89375*19^8*X^5+284375*19^10*X^4+546875*19^12*X^3+625000*19^14*X^2+390625*19^16*X+1953125*19^17) = 0 at h
  simp only [map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem B_ne : B ≠ 0 := by
  intro e
  have h := B_eq
  rw [e] at h
  norm_num at h

theorem B_int : IsIntegral ℤ B := by
  refine ⟨fZ, fZ_monic, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using B_eq

def beta : O := ⟨B,B_int⟩
def T : K := 2 + 1805 / B
theorem T_eq : g T = 0 := by
  unfold g T
  field_simp [B_ne]
  linear_combination 19 * B_eq

def gZ : ℤ[X] := g X
theorem gZ_monic : gZ.Monic := by unfold gZ g; monicity!
theorem gZ_degree : gZ.natDegree = 9 := by unfold gZ g; compute_degree!

theorem T_int : IsIntegral ℤ T := by
  refine ⟨gZ,gZ_monic,?_⟩
  simpa only [g,gZ,eval₂_add,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_ofNat,eval₂_one,eval₂_X] using T_eq

def theta : O := ⟨T,T_int⟩
theorem theta_eq : g theta = 0 := by
  apply Subtype.ext
  change g T = 0
  exact T_eq

theorem Btheta : B * (T - 2) = 1805 := by
  unfold T
  rw [add_sub_cancel_left,mul_div_cancel₀ _ B_ne]


theorem beta_spec : (theta-2)*beta = 1805 := by
  rw [mul_comm]
  apply Subtype.ext
  exact Btheta

abbrev O2 := O ⧸ Ideal.span {(2:O)}
abbrev O4 := O ⧸ Ideal.span {(4:O)}
abbrev res2 : O →+* O2 := Ideal.Quotient.mk _
abbrev res4 : O →+* O4 := Ideal.Quotient.mk _

end Fermat519.RealNine
end
end

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField IsDedekindDomain
local instance hirForGoodDeriv : Fact (Irreducible f) := ⟨f_irreducible⟩

private def eqn {R : Type*} [CommRing R] (x : R) := x^9+75*19^2*x^8+1650*19^4*x^7+16500*19^6*x^6+89375*19^8*x^5+284375*19^10*x^4+546875*19^12*x^3+625000*19^14*x^2+390625*19^16*x+1953125*19^17
private def deriv {R : Type*} [CommRing R] (x : R) := ((9)*x^8+(216600)*x^7+(1505207550)*x^6+(4657542219000)*x^5+(7589529733946875)*x^4+(6974087868248637500)*x^3+(3631219789092920390625)*x^2+(998758357228605151250000)*x^1+(112672427174852018625390625))

private theorem bez {R : Type*} [CommRing R] (x : R) (hx : eqn x = 0) :
    (5:R)^15*19^30 = ((372186)*x^8+(9892733895)*x^7+(75135474595575)*x^6+(251740427450765750)*x^5+(440455838173440682250)*x^4+(431240083142747234256875)*x^3+(237543103779762492451834375)*x^2+(68668521046736063546496078125)*x^1+(8092738592727968551670280468750)) * deriv x := by
  unfold eqn at hx
  unfold deriv
  linear_combination ((-3349674)*x^7+(-78957669105)*x^6+(-521144491369500)*x^5+(-1475662332899801250)*x^4+(-2095093699668694040250)*x^3+(-1560547303173204478768125)*x^2+(-581241964701561383615006250)*x^1+(-85186721371637591840867984375)) * hx

private theorem root_eqn {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    eqn x = 0 := by
  simpa [f,eqn] using hx

private theorem root_int {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    IsIntegral ℤ x := by
  refine ⟨fZ,fZ_monic,?_⟩
  simpa only [fZ,eqn,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using root_eqn hx

private theorem eval_deriv (x : K) :
    (derivative (f.map (algebraMap ℚ K))).eval x = deriv x := by
  norm_num [f,deriv,derivative_pow,derivative_mul,derivative_ofNat]
  <;> ring

theorem good_deriv (v : HeightOneSpectrum O) (h5 : (5:O) ∉ v.asIdeal)
    (h19 : (19:O) ∉ v.asIdeal) {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    v.valuation K ((derivative (f.map (algebraMap ℚ K))).eval x) = 1 := by
  let y : O := ⟨x, root_int hx⟩
  have hy : eqn y = 0 := by
    apply Subtype.ext
    exact root_eqn hx
  have he : deriv x = algebraMap O K (deriv y) := by
    change deriv (algebraMap O K y) = _
    simp only [deriv,map_add,map_mul,map_pow,map_ofNat]
  rw [eval_deriv, he, v.valuation_eq_one_iff_notMem]
  intro hc
  have h : (5:O)^15*19^30 ∈ v.asIdeal := by
    rw [bez y hy]
    exact Ideal.mul_mem_left _ _ hc
  rcases v.isPrime.mem_or_mem h with h|h
  · exact h5 (v.isPrime.mem_of_pow_mem 15 h)
  · exact h19 (v.isPrime.mem_of_pow_mem 30 h)

end Fermat519.RealNine
end
end
