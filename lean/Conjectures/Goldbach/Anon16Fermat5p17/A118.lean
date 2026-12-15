import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.Anon16Fermat5p17.AClassNumber
import Conjectures.Goldbach.Anon16Fermat5p17.QClasses
import Conjectures.Goldbach.Anon16Fermat5p17.AProfiles
import Conjectures.Goldbach.Anon16Fermat5p17.AFinal
import Conjectures.Goldbach.Anon16Fermat5p17.ASinglePrime

section
/- Adapted from Anon16Fermat5p11.Part001 by bangbangcow. -/
namespace F517C17
open Polynomial

theorem irreducible_twisted :
    Irreducible (X^17 - C (-(5^17/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 17)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^17 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega

end F517C17
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part099.
   The degree-17 generators and identities are verified below formally. -/



namespace Fermat517.UnitCert
open NumberField IsDedekindDomain HeightOneSpectrum Fermat517.C17

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem square_classes (hd : Module.finrank ℚ K = 17) (he : b^17=2)
    (z : K) (hz : z ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z))
    (hn : IsSquare (Algebra.norm ℚ z)) :
    ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      SupportedClass b c ∧ z=(u.val:K)*(c:K)*x^2 := by
  have hclass := Fermat517.NormCert.class_one_of_seventeenth_root hd
      (show (b:K)^17=2 by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat])
  exact square_classes_aux hclass hd he z hz hv hn

end Fermat517.UnitCert
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part117. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo Fermat517.C17 Fermat517.NormCert Fermat517.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c17f) := ⟨F517C17.irreducible_twisted⟩

abbrev T := AdjoinRoot c17f
abbrev θ : T := AdjoinRoot.root c17f
def signed (p : B[X]) := AdjoinRoot.mk c17f ((-1)^(upP p).natDegree*upP p)

theorem cm : c17f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 17 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^17=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^17 = -(5^17/4) := F517Good.twist_equality (F:=c17f) rfl
  have hβ := twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^17=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^17=2 := hβ
    rw [h,zero_pow (by decide : 17 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c17f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F517Good.c17_parity_except_five (F:=c17f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F517Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F517Half.COverlap
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part118. -/
namespace F517Half.COverlap
open Polynomial CLocalTwo Fermat517.C17 Fermat517.NormCert Fermat517.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c17f) := ⟨F517C17.irreducible_twisted⟩

theorem all_frontier (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square F517C17.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,hword,x,hx⟩ := global_bad cd hb hns (square_classes cd hb _ hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,fun h => (hword h).map φ,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c17 {x y : ℚ} (hy : 5*y^2=4*x^17+1) : x=1 :=
  c17_of_frontier all_frontier hy

end
end F517Half.COverlap
end
