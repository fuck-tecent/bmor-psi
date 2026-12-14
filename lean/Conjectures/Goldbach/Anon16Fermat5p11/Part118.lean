import Conjectures.Goldbach.Anon16Fermat5p11.Part117
import Conjectures.Goldbach.Anon16Fermat5p11.Part089

namespace F511Half.COverlap
open Polynomial CLocalTwo Fermat511.C11 Fermat511.NormCert Fermat511.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c11f) := ⟨F511C11.irreducible_twisted⟩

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
    hhalf (halve_of_square F511C11.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad cd hb hns (square_classes cd hb _ hz hv hnm)
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c11 {x y : ℚ} (hy : 5*y^2=4*x^11+1) : x=1 :=
  c11_of_frontier all_frontier hy

end
end F511Half.COverlap
