import Conjectures.Goldbach.Anon16Fermat5p47.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p47.Part7DProfile

namespace Fermat547.D47
open F547Half.LocalTwo (B down downKer)

variable {D : Type*} [CommRing D] {ι : B →+* D} {b : D}

theorem integral_gap (h : Dyadic ι down b) (u : B) (hu : down u ≠ 0) :
    (¬ b ∣ (125 + b^2*ι u)) ∧
      ((Gap b 24 (125 + b^2*ι u) ∧ ∃ t : B, u = 3 + 4*t) ∨
       (Gap b 35 (125 + b^2*ι u) ∧ ∃ t : B, u = 1 + 4*t)) := by
  have h4 : b^94 ∣ (4:D) := by
    rw [show 94=47+47 by decide,pow_add,show (4:D) = 2*2 by ring]
    exact mul_dvd_mul h.two h.two
  have hu1 : down u = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  obtain ⟨t,ht⟩ := (downKer (b:=u-1)).mp (by rw [map_sub,map_one,hu1,sub_self])
  constructor
  · intro hd
    have hb : b ∣ b^2*ι u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact h.odd (dvd_neg.mpr (by simpa only [add_sub_cancel_right] using dvd_sub hd hb))
  by_cases h0 : down t = 0
  · right
    obtain ⟨d,hd⟩ := downKer.mp h0
    have he : u = 1+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (-1:D) := by
      rw [dvd_neg]
      exact mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=24) (r:=35) (1+b+b^24) (-1) (by decide) hm).shift
    rw [he,map_add,map_one,map_mul,map_ofNat,show 2*35+2=72 by decide]
    have hid : 125 + b^2*(1+4*ι d) - ((1+b+b^24)^2+2*b^24*(-1)) =
        4*(31 - 745058059692382813*b + b^2*ι d) - 2*b^25 := by
      linear_combination -b*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 72 ≤ 94)).trans h4) _
    · rw [show 72=47+25 by decide,pow_add]
      exact mul_dvd_mul h.two dvd_rfl
  · left
    have ht1 : down t = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h0
    obtain ⟨d,hd⟩ := (downKer (b:=t-1)).mp (by rw [map_sub,map_one,ht1,sub_self])
    have he : u = 3+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (1:D) := mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=2) (r:=24) (1+b+b^24) 1 (by decide) hm).shift
    rw [he,map_add,map_ofNat,map_mul,map_ofNat,show 2*24+2=50 by decide]
    have hid : 125 + b^2*(3+4*ι d) - ((1+b+b^24)^2+2*b^2*1) =
        4*(31 - 745058059692382813*b + b^2*ι d) - 2*b^24*(1+b) := by
      linear_combination -b*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 50 ≤ 94)).trans h4) _
    · apply dvd_mul_of_dvd_left
      rw [show 50=47+3 by decide,pow_add]
      exact mul_dvd_mul h.two (pow_dvd_pow b (by decide))

end Fermat547.D47

noncomputable section
namespace F547D
open Polynomial F547Half F547Half.DOverlap F547Half.DLocalTwo
open F547Half.LocalTwo (B up upP upInj down)
open NumberField IsDedekindDomain Fermat547.D47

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
  change u ∣ d47f-v^2 at hdiv
  change (∀ w : HeightOneSpectrum (𝓞 K), IsSquare (w.valuation K
    (AdjoinRoot.mk d47f ((-1)^(upP p).natDegree*upP p)))) ∧
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk d47f ((-1)^(upP p).natDegree*upP p)))
  rw [signed_pin ha hu hp]
  constructor
  · intro w
    rw [map_mul,map_pow]
    exact (parity hu hdiv w).mul (IsSquare.sq _)
  · rw [map_mul,map_pow]
    exact (norm_square hu hdiv).mul (IsSquare.sq _)

theorem all_frontier {a₃ a₁ : ℕ} (huRows : Rows a₃ a₁ 0 24) (hodd : NoTwo) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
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
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := global_bad huRows hodd hz hns hv w hw
  apply hpin.frontier hp hd hl hθ hunit
  refine ⟨φ c,r,hg,hn _ hbc,by omega,x,?_⟩
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 K) D K]
  exact hx

set_option maxHeartbeats 1000000 in
theorem no_integral (hdata : LocalData) (hodd : NoTwo) (u : B) (hu : down u ≠ 0) {y : ℚ} (hy : y^2 = 4*up u^47 + 5^89) : False := by
  obtain ⟨a₃,a₁,h3,h1,huRows,ht3,ht1⟩ := hdata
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
    change eval (up u) (X^47-C (-(5^89/4))-C (y/2)^2)=0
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
  have clash (Z : K) (A : D) (n : ℕ) (hgap : Gap b n A) (hnn : n = a₃ ∨ n = a₁)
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
    obtain ⟨c,r,hgc,hbc,hr,x,hx⟩ := global_bad huRows hodd h0 hns hval w hw
    have heq : ∃ t : K, algebraMap D K A = algebraMap D K (φ c)*t^2 := by
      refine ⟨x*(lambda:K),?_⟩
      change j A = _
      rw [hAz,hx,mul_pow,mul_assoc]
      exact congrArg (· * (x^2*(lambda:K)^2)) (IsScalarTower.algebraMap_apply (𝓞 K) D K c)
    obtain ⟨t,ht,hbt⟩ := class_to_local hl hba (hunit _ (hn _ hbc)) heq
    have hg' : Gap b r A := by rw [ht]; exact hgc.mul_square hd.prime hbt
    have := hgap.unique hg' hd.prime hd.two (by omega) (by omega)
    omega
  have shifted (t r : ℕ) (hr : r = a₃ ∨ r = a₁) (ht : ∃ d : B, u = (t:B)+4*d)
      (hTw : Twist t r) : False := by
    obtain ⟨e,he⟩ := hTw
    have hg' : Gap b r (a*φ e.val) := by
      apply (he φ hd.prime (five_unit w hw)).shift
      obtain ⟨d,hd'⟩ := ht
      have h4 : b^94 ∣ (4:D) := by
        rw [show 94=47+47 by decide,pow_add,show (4:D) = 2*2 by ring]
        exact mul_dvd_mul hd.two hd.two
      change b^(2*r+2) ∣ a*φ e.val - φ (125+lambda^2*(t:𝓞 K))*φ e.val
      unfold a
      rw [hd',map_add,map_natCast,map_mul,map_ofNat,map_add,map_ofNat,map_mul,map_pow,map_natCast]
      change b^(2*r+2) ∣ (125+b^2*((t:D)+4*ι d))*φ e.val-(125+b^2*(t:D))*φ e.val
      rw [show (125+b^2*((t:D)+4*ι d))*φ e.val-(125+b^2*(t:D))*φ e.val =
        4*(b^2*ι d*φ e.val) by ring]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow b (show 2*r+2 ≤ 94 by omega)).trans h4) _
    apply clash (z*(e.val:K)) _ r hg' hr
    · have he' : j (φ e.val) = (e.val:K) :=
        (IsScalarTower.algebraMap_apply (𝓞 K) D K e.val).symm
      rw [map_mul,hA,he',mul_right_comm]
    · intro hmul
      rcases hd.prime.dvd_or_dvd hmul with h1|h2
      · exact ha h1
      · exact hd.prime.not_isUnit (isUnit_of_dvd_unit h2 (e.isUnit.map φ))
    · intro v
      have he1 : v.valuation K (e.val:K) = 1 :=
        v.valuation_eq_one_iff_notMem.mpr (fun h =>
          v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h e.isUnit))
      rw [map_mul,he1,mul_one]
      exact hv v
  rcases hg with ⟨hg24,ht⟩|⟨hg35,ht⟩
  · rcases ht3 with h|h
    · exact clash z a 24 hg24 (Or.inl h.symm) hA ha hv
    · exact shifted 3 a₃ (Or.inl rfl) (by simpa using ht) h
  · rcases ht1 with h|h
    · exact clash z a 35 hg35 (Or.inr h.symm) hA ha hv
    · exact shifted 1 a₁ (Or.inr rfl) (by simpa using ht) h

theorem noD47 (hdata : LocalData) (hodd : NoTwo) : ∀ x y : ℚ, y^2 = 4*x^47 + 5^89 → False := by
  intro x y hy
  have hh : ((y-5684341886080801486968994140625)/2)^2 + 5684341886080801486968994140625*((y-5684341886080801486968994140625)/2) =
      x^47+5^88 := by linear_combination hy/4
  by_cases hx : ∃ u : B, up u=x
  · obtain ⟨u,rfl⟩ := hx
    obtain ⟨l,_,hl⟩ := integral_y hh
    have hm := congrArg down hl
    simp only [map_add,map_mul,map_pow,map_ofNat] at hm
    have h : ∀ i j : ZMod 2, i^2+5684341886080801486968994140625*i=j^47+5^88 → j ≠ 0 := by decide
    exact no_integral hdata hodd u (h _ _ hm) hy
  · obtain ⟨L,hL,hh',hf⟩ := exact_escape hh hx
    obtain ⟨_,_,_,_,huRows,_⟩ := hdata
    exact hf (all_frontier huRows hodd L hL hh')

end F547D
end
