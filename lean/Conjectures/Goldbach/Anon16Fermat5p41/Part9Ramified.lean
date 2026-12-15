import Conjectures.Goldbach.Anon16Fermat5p41.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p41.Part7DUnits
import Conjectures.Goldbach.Anon16Fermat5p41.Part8Integral

noncomputable section
namespace F541D
open Polynomial F541Half F541Half.DOverlap F541Half.DLocalTwo
open F541Half.LocalTwo (B up upP upInj down)
open NumberField IsDedekindDomain Fermat541.D41

def signed (p : B[X]) := AdjoinRoot.mk f ((-1)^(upP p).natDegree*upP p)

theorem signed_eval (p : B[X]) :
    signed p=(-1:K)^p.natDegree*p.eval₂ ((algebraMap ℚ K).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:K)^(p.map up).natDegree*eval₂ (algebraMap ℚ K) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  change u ∣ d41f-v^2 at hdiv
  change (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K
    (AdjoinRoot.mk d41f ((-1)^(upP p).natDegree*upP p)))) ∧
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk d41f ((-1)^(upP p).natDegree*upP p)))
  rw [signed_pin ha hu hp]
  constructor
  · intro w
    rw [map_mul,map_pow]
    exact (parity hu hdiv w).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (norm_square hu hdiv).mul (IsSquare.sq _)

theorem all_frontier (data : UnitData) (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨S,hcS,hS,hs3,hs1⟩ := data
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  have hθ : (algebraMap D K (φ lambda))^2*θ= -125 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
    exact lambda_theta
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,_⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad hcS hS hodd hz hns hv w hw
  apply hpin.frontier hp hd hl hθ hunit
  refine ⟨φ c,r,hg,hn _ hbc,(hS _ hr).1,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
  exact hx

set_option maxHeartbeats 1200000 in
theorem no_integral (data : UnitData) (hodd : NoTwo) (u : B) (hu : down u ≠ 0) {y : ℚ} (hy : y^2 = 4*up u^41 + 5^77) : False := by
  obtain ⟨S,hcS,hS,hs3,hs1⟩ := data
  obtain ⟨w,hw⟩ := place_exists
  let D := AtTwo w
  let φ := algebraMap (𝓞 K) D
  let b := φ lambda
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ :=
    dyadic_at_prime w hw lambda lambda_pow (local_prime w hw) (local_span w hw)
  let j := algebraMap D K
  let z := algebraMap ℚ K (up u) - θ
  let a := 125 + b^2*ι u
  obtain ⟨ha,hg⟩ := integral_gap hd u hu
  change ¬ b ∣ a at ha
  have hdiv : X-C (up u) ∣ f-C (y/2)^2 := by
    rw [dvd_iff_isRoot]
    change eval (up u) (X^41-C (-(5^77/4))-C (y/2)^2)=0
    rw [eval_sub,eval_sub,eval_pow,eval_X,eval_C,eval_pow,eval_C]
    linear_combination -hy/4
  have hv := parity (monic_X_sub_C _) hdiv
  have hz : AdjoinRoot.mk f ((-1)^(X-C (up u)).natDegree*(X-C (up u))) = z := by
    rw [natDegree_X_sub_C,pow_one,neg_one_mul,map_neg,map_sub,AdjoinRoot.mk_X,
      AdjoinRoot.mk_C,neg_sub]
    rfl
  rw [hz] at hv
  have ht' : j b = (lambda:K) :=
    (IsScalarTower.algebraMap_apply (𝓞 K) D K lambda).symm
  have hv' : j (ι u) = algebraMap ℚ K (up u) := DFunLike.congr_fun he u
  have hA : j a = z*(lambda:K)^2 := by
    unfold a z
    rw [map_add,map_ofNat,map_mul,map_pow,ht',hv']
    linear_combination lambda_theta
  have clash (Z : K) (A : D) (n : ℕ) (hgap : Gap b n A) (hnn : n < 41) (hmiss : n ∉ S)
      (hAz : j A = Z*(lambda:K)^2) (hba : ¬ b ∣ A)
      (hval : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K Z)) : False := by
    have h0 : Z ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at hAz
      exact hba (by rw [hl (hAz.trans (map_zero j).symm)];exact dvd_zero _)
    have hns : ¬ IsSquare Z := by
      rintro ⟨x,hx⟩
      have heq : ∃ t : K, algebraMap D K A = algebraMap D K 1*t^2 := by
        refine ⟨x*(lambda:K),?_⟩
        change j A = _
        rw [hAz,hx,map_one,mul_pow,one_mul,sq x]
      obtain ⟨t,ht,_⟩ := class_to_local hl hba isUnit_one heq
      rw [one_mul] at ht
      exact hgap.no_square hd.prime hd.two (by omega) t ht
    obtain ⟨c,r,hgc,hbc,hr,x,hx⟩ := global_bad hcS hS hodd h0 hns hval w hw
    have heq : ∃ t : K, algebraMap D K A = algebraMap D K (φ c)*t^2 := by
      refine ⟨x*(lambda:K),?_⟩
      change j A = _
      rw [hAz,hx,mul_pow,mul_assoc]
      exact congrArg (· * (x^2*(lambda:K)^2)) (IsScalarTower.algebraMap_apply (𝓞 K) D K c)
    obtain ⟨t,ht,hbt⟩ := class_to_local hl hba (hunit _ (hn _ hbc)) heq
    have hg' : Gap b r A := by rw [ht]; exact hgc.mul_square hd.prime hbt
    have hr' := (hS r hr).1
    have hnr := hgap.unique hg' hd.prime hd.two hnn (by omega)
    exact hmiss (hnr.symm ▸ hr)
  have shifted (t : ℕ) (ht : Shift S t) (hu' : ∃ d : B, u = t + 4*d) : False := by
    obtain ⟨n,v,hn0,hmiss,hg'⟩ := ht
    obtain ⟨d,hd'⟩ := hu'
    have hp := hg' φ hd.prime (five_unit w hw)
    have hgap : Gap b n (a*φ v.val) := by
      apply hp.shift
      have h4 : b^82 ∣ (4:D) := by
        rw [show 82=41+41 by decide,pow_add,show (4:D) = 2*2 by ring]
        exact mul_dvd_mul hd.two hd.two
      have hid : a*φ v.val - φ (125 + lambda^2 * (t:𝓞 K)) * φ v.val =
          4 * (b^2 * ι d * φ v.val) := by
        unfold a b
        rw [hd',map_add,map_mul,map_natCast,map_ofNat,map_add,map_ofNat,map_mul,map_pow,map_natCast]
        ring
      rw [hid]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by omega : 2*n+2 ≤ 82)).trans h4) _
    apply clash (z*(v.val:K)) _ _ hgap hn0 hmiss
    · rw [map_mul,hA]
      have htv : j (φ v.val) = (v.val:K) :=
        (IsScalarTower.algebraMap_apply (𝓞 K) D K v.val).symm
      rw [htv]
      ring
    · exact fun h => (hd.prime.dvd_or_dvd h).elim ha
        (fun e => hd.prime.not_isUnit (isUnit_of_dvd_unit e (v.isUnit.map φ)))
    · intro q
      have huq : v.val ∉ q.asIdeal :=
        fun e => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem e v.isUnit)
      rw [map_mul,RingOfIntegers.coe_eq_algebraMap,q.valuation_eq_one_iff_notMem.mpr huq,mul_one]
      exact hv q
  rcases hg with ⟨hg21,hu3⟩|⟨hg31,hu1⟩
  · rcases hs3 with h|h
    · exact clash z a 21 hg21 (by decide) h hA ha hv
    · exact shifted 3 h (by simpa using hu3)
  · rcases hs1 with h|h
    · exact clash z a 31 hg31 (by decide) h hA ha hv
    · exact shifted 1 h (by simpa using hu1)

theorem noD41 (data : UnitData) (hodd : NoTwo) : ∀ x y : ℚ, y^2 = 4*x^41 + 5^77 → False := by
  intro x y hy
  have hh : ((y-363797880709171295166015625)/2)^2 + 363797880709171295166015625*((y-363797880709171295166015625)/2) =
      x^41+5^76 := by linear_combination hy/4
  by_cases hx : ∃ u : B, up u=x
  · obtain ⟨u,rfl⟩ := hx
    obtain ⟨l,_,hl⟩ := integral_y hh
    have hm := congrArg down hl
    simp only [map_add,map_mul,map_pow,map_ofNat] at hm
    have h : ∀ i j : ZMod 2, i^2+363797880709171295166015625*i=j^41+5^76 → j ≠ 0 := by decide
    exact no_integral data hodd u (h _ _ hm) hy
  · obtain ⟨L,hL,hh',hf⟩ := exact_escape hh hx
    exact hf (all_frontier data hodd L hL hh')

end F541D
end
