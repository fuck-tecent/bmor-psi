import Conjectures.Goldbach.Anon16Fermat5p47.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p47.Part7Combine
import Conjectures.Goldbach.Anon16Fermat5p47.Part7CUnits

namespace Fermat547.Cert
theorem twist_roundtrip {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^47 = -(5^47/4)) : -5 / (-2 * x^23 / 5^23)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 47 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx
end Fermat547.Cert
namespace F547Half.COverlap
open Polynomial CLocalTwo Fermat547.C47 Fermat547.Cert Fermat547.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c47f) := ⟨F547C47.irreducible_twisted⟩

abbrev T := AdjoinRoot c47f
abbrev θ : T := AdjoinRoot.root c47f
def signed (p : B[X]) := AdjoinRoot.mk c47f ((-1)^(upP p).natDegree*upP p)

theorem cm : c47f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 47 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^47=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^47 = -(5^47/4) := F547Good.twist_equality (F:=c47f) rfl
  have hβ := F547Good.twist_to_pure ht
  let b : 𝓞 T := ⟨_,F547Good.integral_generator hβ⟩
  have hb : b^47=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^47=2 := hβ
    rw [h,zero_pow (by decide : 47 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c47f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F547Good.c47_parity_except_five (F:=c47f) rfl hu hdiv w hw
    rw [hz]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (F511Norm.signed_norm_square cm hu hdiv).mul (IsSquare.sq _)

theorem mapped_gap {A D : Type*} [CommRing A] [CommRing D] {a c : A} {r : ℕ}
    (h : Gap a r c) (φ : A →+* D) (hn : ∀ x : A, ¬a ∣ x → ¬φ a ∣ φ x) :
    Gap (φ a) r (φ c) := by
  obtain ⟨x,y,e,hy⟩ := h
  exact ⟨φ x,φ y,by rw [e,map_add,map_mul,map_pow,map_pow],hn _ hy⟩

end
end F547Half.COverlap
namespace F547Half.COverlap
open Polynomial CLocalTwo Fermat547.C47 Fermat547.Cert Fermat547.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c47f) := ⟨F547C47.irreducible_twisted⟩

def NoTwo : Prop := ∀ c : ClassGroup (𝓞 T), c^2 = 1 → c = 1


set_option maxHeartbeats 1200000 in
theorem all_frontier (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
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
    hhalf (halve_of_square F547C47.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  let ok := fun r : ℕ => r ≤ 23 ∨ 24 < r ∧ r < 46
  obtain ⟨hc,f,hf,hs⟩ := family_full hprime hb
  have rows : Fermat547.C47.Rows b ok (Bool × Code) := by
    apply augment hprime hb cd (show ok 35 by unfold ok;decide) (delta_gap hprime hb) hc f hf
    intro i j hij
    obtain ⟨r,_,hr,hg⟩ := hs i j hij
    exact ⟨r,by unfold ok;omega,hr.2.2,hg⟩
  have prof : Profile b ok := profile hprime hb (classify hodd cd hb)
    (fun n hn => by unfold ok at hn;omega) rows
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := prof _ ⟨hz,hv,Or.inl hnm⟩ hns
  unfold ok at hr
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c47 (hodd : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^47+1) : x=1 :=
  c47_of_frontier (all_frontier hodd) hy

end
end F547Half.COverlap
