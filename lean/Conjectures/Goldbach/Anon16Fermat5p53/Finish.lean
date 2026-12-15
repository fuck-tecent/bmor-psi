import Conjectures.Goldbach.Anon16Fermat5p53.Agreement
import Conjectures.Goldbach.Anon16Fermat5p53.Halving

namespace F553Half.COverlap
open Polynomial GoodTwo CLocalTwo F553Profile Fermat553.C53
open Fermat553.UnitCert (mask)
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
variable {ι : B →+* D} {b : D} {t : K}
variable {I L : Ideal Rational} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

omit [IsDomain D] in
theorem weighted_add_two (ι : B →+* D) (b : D) (n : ℕ) (p q : B[X]) :
    weighted ι b n (p+2*q) = weighted ι b n p + 2*weighted ι b n q := by
  rw [weighted,weighted,weighted,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_add,← map_ofNat (C : B →+* B[X]) 2,coeff_C_mul,map_add,map_mul,map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
theorem Place.exclude (a : Place ι b t) [IsIntegrallyClosedIn D K]
    (ho : Origin I p H k d i) (hshape : Shape p H k i) (hn : n<k)
    (hL : Good L) (hu : IsUnit u.norm.leadingCoeff)
    (he : (L.comap inc)^(2^n) = Ideal.span {u}*(I.comap inc))
    (hq : q.Monic) (hpin : Pinned L q)
    (hc : Bad b ((-1:K)^q.natDegree*q.eval₂ ((algebraMap D K).comp ι) t)) : False := by
  obtain ⟨G,E,hready⟩ := hpin.prepare hq
  obtain ⟨hne,⟨j,hj,hdj⟩,s,hval,hkey⟩ :=
    hready.gap a.dy a.inj a.root a.localUnit hq hc
  have hG : Signal ((L.comap inc)^exponent) (q^exponent) G 1 j :=
    ⟨by decide,by omega,hready.near,hready.degree,hready.unit,
      E,by rw [pow_one];exact hready.error,hne,hdj⟩
  have hp := ho.2.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hscaled := ho.signal.scale hu hlink hp
  have hA := hscaled.odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  by_cases hi : i=26
  · exact hA.clash hB (by omega) hg' hd hs
  have hdir := a.odd hscaled (a.scale ho.signal (a.start hshape hi) hu hlink hp)
  rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at hdir
  let m := (q^exponent).natDegree
  let w := weighted ι b m E
  let z := weighted ι b m G.norm
  have hz : z=s^2 := by
    rw [hready.error,weighted_add_two] at hval
    exact add_right_cancel hval
  obtain ⟨c,hdc⟩ := isUnit_iff_exists_inv.mp (a.unit hG.full)
  let x := w*c
  have hx : b ∣ x := by
    obtain ⟨v,hv,_⟩ := a.dy.low (by omega : j ≤ 26) hne hdj
    unfold x w m
    rw [hv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have hratio : weighted ι b m (C G.norm.leadingCoeff*q^exponent) = z*(1+2*x) := by
    change z*c=1 at hdc
    change weighted ι b m _ = s^2 + 2*w at hval
    rw [hval,←hz]
    unfold x
    linear_combination -2*w*hdc
  have hratio' := hratio
  rw [a.const _ (le_refl _)] at hratio'
  have hh := a.same hA hB hn hdir (a.rise hG hratio' n) hg' hd hs
  rw [hz] at hratio
  exact mask_impossible a.dy.prime a.dy.two hratio hkey
    (dir_recover a.dy.prime a.dy.two hx a.localUnit n hh)

end
end F553Half.COverlap
namespace F553Half.COverlap
open Polynomial CLocalTwo Fermat553.C53 Fermat553.Cert Fermat553.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c53f) := ⟨Fermat553.C53.irreducible_twisted⟩

set_option maxHeartbeats 800000 in
theorem c53 (hodd : NoTwo) {x y : ℚ} (hy : 5*y^2=4*x^53+1) : x=1 := by
  by_contra hne
  obtain ⟨I,q,H,k,d,i,ho,hshape,n,L,w,hn0,hhalf,hL,_,⟨r,hr,hrw⟩,hlink⟩ :=
    maximal_obstruction hy hne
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
    hhalf (halve_of_square Fermat553.C53.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hbound,hkey,z,hz0⟩ := global_bad cd hb hns (factor_class hodd cd hb hz hv hnm)
  have place : Place ι (φ b) θ := ⟨hd,hl,hθ',hunit⟩
  apply place.exclude ho hshape hn0 hL (normUnit hr hrw) hlink hp hpin
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hbound,?_,z,?_⟩
  · intro m
    obtain ⟨j,hj,hg'⟩ := hkey m
    have hm := mapped_gap hg' φ hn
    rw [map_mul,probe_map] at hm
    exact ⟨j,hj,hm⟩
  · rw [he,←signed_eval]
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hz0

end
end F553Half.COverlap
