import Conjectures.Goldbach.Anon16Fermat5p13.A115
import Conjectures.Goldbach.Anon16Fermat5p13.A108
import Conjectures.Goldbach.Anon16Fermat5p13.A116
import Conjectures.Goldbach.Anon16Fermat5p13.A001
import Conjectures.Goldbach.Anon16Fermat5p13.A071
import Conjectures.Goldbach.Anon16Fermat5p13.A099
import Conjectures.Goldbach.Anon16Fermat5p13.A084
import Conjectures.Goldbach.Anon16Fermat5p13.A070

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part117. -/
namespace F513Half.COverlap
open Polynomial CLocalTwo Fermat513.C13 Fermat513.NormCert Fermat513.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c13f) := ⟨F513C13.irreducible_twisted⟩

abbrev T := AdjoinRoot c13f
abbrev θ : T := AdjoinRoot.root c13f
def signed (p : B[X]) := AdjoinRoot.mk c13f ((-1)^(upP p).natDegree*upP p)

theorem cm : c13f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 13 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^13=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^13 = -(5^13/4) := F513Good.twist_equality (F:=c13f) rfl
  have hβ := twist_to_pure ht
  let b : 𝓞 T := ⟨_,integral_generator hβ⟩
  have hb : b^13=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^13=2 := hβ
    rw [h,zero_pow (by decide : 13 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c13f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F513Good.c13_parity_except_five (F:=c13f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F513Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F513Half.COverlap
