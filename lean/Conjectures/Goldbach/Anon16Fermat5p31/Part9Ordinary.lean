import Conjectures.Goldbach.Anon16Fermat5p31.Part8Window
import Conjectures.Goldbach.Anon16Fermat5p31.Part7Support


namespace Fermat531.C31
open NumberField
variable {K : Type*} [Field K] [NumberField K]

def Count (K : Type*) [Field K] [NumberField K] :=
  ∃ label : K → Fin (2^26), ∀ x y : K, Supported x → Supported y →
    label x = label y → ∃ z : K, x = y*z^2

def Profile (b : 𝓞 K) :=
  ∀ z : K, Supported z → ¬ IsSquare z →
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ r < 26 ∧ ∃ x : K, z=(c:K)*x^2

theorem profile {b : 𝓞 K} (hp : Prime b) (hb : b^31 = 2) (h : Count K)
    (hrows : ∀ r < 26, BasisRow b r) : Profile b := by
  obtain ⟨I,hI,hc,f,⟨i0,h0⟩,hs,hg⟩ := rows_full hp hrows
  obtain ⟨label,hl⟩ := h
  let t : I → Fin (2^26) := fun i => label (f i:K)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hn
    obtain ⟨n,_,hn',hg'⟩ := hg i j hn
    obtain ⟨z,hz⟩ := hl _ _ (hs i).1 (hs j).1 he
    have he' : algebraMap (𝓞 K) K (f i*f j) = ((f j:K)*z)^2 := by
      rw [map_mul]
      change (f i:K)*(f j:K) = _
      rw [hz]
      ring
    obtain ⟨x,hx⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
      (R:=𝓞 K) (A:=K) (by decide : 0<2)
      (show IsIntegral (𝓞 K) (((f j:K)*z)^2) by rw [←he'];exact isIntegral_algebraMap)
    exact hg'.no_square hp hb (by omega) x
      (IsFractionRing.injective (𝓞 K) K (by rw [map_pow,hx,he']))
  have ht := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,by rw [Fintype.card_fin];exact hc⟩).2
  intro z hz hns
  obtain ⟨i,hi'⟩ := ht (label z)
  obtain ⟨x,hx⟩ := hl z _ hz (hs i).1 hi'.symm
  have hne : i ≠ i0 := by
    rintro rfl
    apply hns
    rw [hx,h0,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨r,_,hr,hg'⟩ := hg i i0 hne
  rw [h0,mul_one] at hg'
  exact ⟨_,r,hg',(hs i).2,hr,x,hx⟩

end Fermat531.C31

namespace Fermat531.Cert
theorem twist_roundtrip {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^31 = -(5^31/4)) : -5 / (-2 * x^15 / 5^15)^2 = x := by
  have hx0 : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 31 ≠ 0)] at hx; norm_num at hx
  field_simp
  linear_combination -4*hx
end Fermat531.Cert
namespace F531Half.COverlap
open Polynomial CLocalTwo Fermat531.C31 Fermat531.Cert Fermat531.UnitCert
open LocalTwo (B up upP down upInj)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c31f) := ⟨F531C31.irreducible_twisted⟩

abbrev T := AdjoinRoot c31f
abbrev θ : T := AdjoinRoot.root c31f
def signed (p : B[X]) := AdjoinRoot.mk c31f ((-1)^(upP p).natDegree*upP p)

theorem cm : c31f.Monic := monic_X_pow_sub_C _ (by decide)
theorem cd : Module.finrank ℚ T = 31 :=
  (AdjoinRoot.powerBasis cm.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim cm.ne_zero).trans (natDegree_X_pow_sub_C _))

theorem pure_exists : ∃ b : 𝓞 T, b^31=2 ∧ (b:T)^2*θ= -5 := by
  have ht : θ^31 = -(5^31/4) := F531Good.twist_equality (F:=c31f) rfl
  have hβ := F531Good.twist_to_pure ht
  let b : 𝓞 T := ⟨_,F531Good.integral_generator hβ⟩
  have hb : b^31=2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hβ
  have hne : (b:T) ≠ 0 := by
    intro h
    have hβ' : (b:T)^31=2 := hβ
    rw [h,zero_pow (by decide : 31 ≠ 0)] at hβ'
    norm_num at hβ'
  have hh : -5 / (b:T)^2=θ := twist_roundtrip ht
  exact ⟨b,hb,by rw [mul_comm];exact ((div_eq_iff (pow_ne_zero _ hne)).mp hh).symm⟩

theorem signed_eval (p : B[X]) :
    signed p=(-1:T)^p.natDegree*p.eval₂ ((algebraMap ℚ T).comp up) θ := by
  rw [signed,map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change (-1:T)^(p.map up).natDegree*eval₂ (algebraMap ℚ T) θ (p.map up) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map]

theorem signed_support {a u v : ℚ[X]} {p : B[X]} (ha : a ≠ 0) (hu : u.Monic)
    (hdiv : u ∣ c31f-v^2) (hp : upP p=(normalize a)^2*u) :
    (∀ w : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ w.asIdeal → IsSquare (w.valuation T (signed p))) ∧
    IsSquare (Algebra.norm ℚ (signed p)) := by
  rw [signed,signed_pin ha hu hp]
  constructor
  · intro w hw
    rw [map_mul,map_pow]
    obtain ⟨z,hz⟩ := F531Good.c31_parity_except_five (F:=c31f) rfl hu hdiv w hw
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
end F531Half.COverlap
namespace F531Half.COverlap
open Polynomial CLocalTwo Fermat531.C31 Fermat531.Cert Fermat531.UnitCert
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c31f) := ⟨F531C31.irreducible_twisted⟩


theorem twist_clash {D : Type*} [CommRing D] [IsDomain D] [Algebra D T]
    [Algebra (𝓞 T) D] [IsScalarTower (𝓞 T) D T] [IsIntegrallyClosedIn D T]
    (φ : 𝓞 T →+* D) (hφ : φ = algebraMap (𝓞 T) D)
    {b : 𝓞 T} (hb : b^31 = 2) (hprof : Profile b)
    {ι : B →+* D} (hd : Dyadic ι down (φ b)) (hl : Function.Injective (algebraMap D T))
    (he : (algebraMap D T).comp ι = (algebraMap ℚ T).comp up)
    (hθ : (algebraMap D T (φ b))^2*θ= -5)
    (hu : ∀ d : D, ¬ φ b ∣ d → IsUnit d)
    (hn : ∀ x : 𝓞 T, ¬ b ∣ x → ¬φ b ∣ φ x)
    {L : Ideal Rational} {p : B[X]} (hp : p.Monic) (hz : Supported (signed p))
    {G : Integral} {E : B[X]} (a : Ready L p G E) (Z : D)
    (hZ : Z = allZ (φ b) ∨ Z = halfZ (φ b)) :
    ∃ e : D, Gap (φ b) 26 (e*Z) ∧ ¬ Gap (φ b) 26
      (e*weighted ι (φ b) (p^exponent).natDegree (C G.norm.leadingCoeff*p^exponent)) := by
  obtain ⟨U,hU,hZU⟩ : ∃ U : 𝓞 T, (U = allZ b ∨ U = halfZ b) ∧ φ U = Z := by
    rcases hZ with rfl|rfl
    · exact ⟨_,Or.inl rfl,by simp [allZ,map_ofNat]⟩
    · exact ⟨_,Or.inr rfl,by simp [halfZ,map_ofNat]⟩
  obtain ⟨e,he5,hen,heg⟩ := twists cd b hb U hU
  refine ⟨φ e,by rw [←hZU,←map_mul];exact mapped_gap heg φ hn,?_⟩
  intro hg
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  let W := weighted ι (φ b) n q
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : F531Profile.Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  obtain ⟨u,hW,hbu⟩ := hd.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hW
  have hw : ¬ φ b ∣ φ e * W := by
    intro h
    rcases hd.prime.dvd_or_dvd h with h1|h2
    · have h5 := h1.trans (map_dvd φ he5)
      rw [map_ofNat] at h5
      exact hd.odd (dvd_neg.mpr h5)
    · exact hbu (hW ▸ h2)
  have hmap (c : 𝓞 T) : algebraMap D T (φ c) = (c:T) := by
    rw [hφ,←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  have hsq : ∃ v : T, algebraMap D T (φ e * W) = ((e:T)*signed p)*v^2 := by
    obtain ⟨v,hv⟩ := leading_sign G
    let f := (algebraMap D T).comp ι
    have hq' : q.eval₂ f θ = (f v)^2 * (signed p)^exponent := by
      unfold q
      rw [signed_eval,←he,eval₂_mul,eval₂_C,eval₂_pow,hv,a.degree,natDegree_pow,map_mul,map_pow,map_neg,map_one,
        map_pow,mul_comm exponent,pow_mul,mul_pow]
      unfold f
      ring
    obtain ⟨k,hk⟩ := exponent_odd
    refine ⟨algebraMap D T (φ b)^n*f v*(signed p)^k,?_⟩
    unfold W
    rw [map_mul,hmap,weighted_eval _ _ _ hθ hq.le,hq',hk,pow_succ _ (2*k),mul_comm 2 k,pow_mul (signed p),
      mul_comm 2 n,pow_mul]
    ring
  obtain ⟨v,hv⟩ := hsq
  by_cases hs : IsSquare ((e:T)*signed p)
  · obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hs
    have hh : ∃ t : T, algebraMap D T (φ e*W) = algebraMap D T 1*t^2 :=
      ⟨x*v, by rw [hv,hx,map_one,mul_pow,one_mul]⟩
    obtain ⟨y,hy,_⟩ := class_to_local hl hw isUnit_one hh
    exact hg.no_square hd.prime hd.two (by decide) y (by rw [one_mul] at hy;exact hy)
  obtain ⟨c,r,hg',hbc,hr,x,hx⟩ := hprof _ ((of_divisor he5 hen).mul hz) hs
  have hh : ∃ t : T, algebraMap D T (φ e*W) = algebraMap D T (φ c)*t^2 :=
    ⟨x*v,by rw [hv,hx,hmap,mul_pow,mul_assoc]⟩
  obtain ⟨y,hy,hy'⟩ := class_to_local hl hw (hu _ (hn _ hbc)) hh
  have hgap : Gap (φ b) r (φ e*W) := by
    rw [hy]
    exact (mapped_gap hg' φ hn).mul_square hd.prime hy'
  have := hg.unique hgap hd.prime hd.two (by decide) (by omega)
  omega

theorem all_frontier (hc : ∀ b : 𝓞 T, b^31=2 → Profile b) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : WindowFrontier L := by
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
    hhalf (halve_of_square F531C31.irreducible_twisted ha hu hdiv hI heq hz hs)

  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  have hs : Supported (signed p) := ⟨hz,hv,Or.inl hnm⟩
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := hc b hb _ hs hns
  apply hpin.window_frontier hp hd hl hθ' hunit
  · refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,hr,x,?_⟩
    rw [he,←signed_eval]
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hx
  intro G E a Z hZ
  exact twist_clash φ rfl hb (hc b hb) hd hl he hθ' hunit hn hp hs a Z hZ

theorem c31 (hc : ∀ b : 𝓞 T, b^31=2 → Profile b) {x y : ℚ} (hy : 5*y^2=4*x^31+1) : x=1 :=
  c31_of_window (all_frontier hc) hy

end
end F531Half.COverlap
