import Conjectures.Goldbach.Anon16Fermat5p19.Cluster016
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster011
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot

section
noncomputable section
namespace Fermat519.C19
open F519Half NumberField
open LocalTwo (B M up down downKer)
open scoped NumberField nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

private theorem odd_int_unit {D : Type*} [CommRing D] {b : D}
    (hb : b^19=2) (hp : Prime b) (m : M) : ¬ b ∣ Int.castRingHom D m.val := by
  have hu : (m.val : ZMod 2) ≠ 0 := m.prop
  have he : (m.val : ZMod 2) = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  have hd : (2:ℤ) ∣ m.val-1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub,he,Int.cast_one,sub_self])
  have hz := map_dvd (Int.castRingHom D) hd
  rw [map_sub,map_one,map_ofNat] at hz
  have h2 : b ∣ (2:D) := hb ▸ dvd_pow_self b (by decide : 19 ≠ 0)
  intro h
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  simpa only [sub_sub_cancel] using dvd_sub h (h2.trans hz)

variable {b : 𝓞 K} [(Ideal.span {b}).IsPrime]
abbrev RingAt (b : 𝓞 K) [(Ideal.span {b}).IsPrime] := Localization.AtPrime (Ideal.span {b})


theorem dyadic_at_prime (hb : b^19=2) (hp : Prime b) :
    ∃ (_alg : Algebra (RingAt b) K) (ι : B →+* (RingAt b)),
      IsScalarTower (𝓞 K) (RingAt b) K ∧ IsIntegrallyClosedIn (RingAt b) K ∧
      Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) ∧ Function.Injective (algebraMap (RingAt b) K) ∧
      (algebraMap (RingAt b) K).comp ι = (algebraMap ℚ K).comp up ∧
      (∀ d : (RingAt b), ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d → IsUnit d) ∧
      (∀ x : 𝓞 K, ¬ b ∣ x → ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ (algebraMap (𝓞 K) (RingAt b)) x) := by
  let P : Ideal (𝓞 K) := Ideal.span {b}
  let S := P.primeCompl
  have hS : S ≤ (𝓞 K)⁰ := P.primeCompl_le_nonZeroDivisors
  have hunit (s : S) : IsUnit (algebraMap (𝓞 K) K s.val) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (IsFractionRing.injective _ _)
      |>.mpr (nonZeroDivisors.ne_zero (hS s.property)))
  let j : (RingAt b) →+* K := IsLocalization.lift hunit
  let alg : Algebra (RingAt b) K := j.toAlgebra
  have ht : IsScalarTower (𝓞 K) (RingAt b) K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq (S:=(RingAt b)) hunit x).symm)
  let _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (RingAt b) K
  let _ := isIntegrallyClosed_of_isLocalization (RingAt b) S hS
  have hcl : IsIntegrallyClosedIn (RingAt b) K := inferInstance
  have hmax : Ideal.span {(algebraMap (𝓞 K) (RingAt b)) b} = IsLocalRing.maximalIdeal (RingAt b) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {b}) (RingAt b),
        Ideal.map_span,Set.image_singleton]
  have hprime : Prime ((algebraMap (𝓞 K) (RingAt b)) b) := by
    have hne := (map_ne_zero_iff _ (IsLocalization.injective (RingAt b) hS)).mpr hp.ne_zero
    rw [←Ideal.span_singleton_prime hne,hmax]
    infer_instance
  have hb' : ((algebraMap (𝓞 K) (RingAt b)) b)^19=2 := by rw [←map_pow,hb,map_ofNat]
  have hu (d : (RingAt b)) (hd : ¬(algebraMap (𝓞 K) (RingAt b)) b ∣ d) : IsUnit d := by
    rw [← IsLocalRing.notMem_maximalIdeal,←hmax,Ideal.mem_span_singleton]; exact hd
  let ι : B →+* (RingAt b) := IsLocalization.lift (fun m : M => hu _ (odd_int_unit hb' hprime m))
  have hι : Dyadic ι down ((algebraMap (𝓞 K) (RingAt b)) b) := by
    refine ⟨hprime,hb',?_,?_⟩
    · intro x hx
      simpa only [map_ofNat] using map_dvd ι (downKer.mp hx)
    · intro x hx hd
      have h1 : down x=1 := (show ∀ z : ZMod 2, z ≠ 0 → z=1 by decide) _ hx
      have h := map_dvd ι (downKer.mp (show down (x-1)=0 by rw [map_sub,map_one,h1,sub_self]))
      rw [map_ofNat,map_sub,map_one] at h
      have h2 : (algebraMap (𝓞 K) (RingAt b)) b ∣ (2:(RingAt b)) := hb' ▸ dvd_pow_self _ (by decide : 19 ≠ 0)
      apply hprime.not_isUnit
      apply isUnit_of_dvd_one
      simpa only [sub_sub_cancel] using dvd_sub hd (h2.trans h)
  refine ⟨alg,ι,ht,hcl,hι,IsFractionRing.injective _ _,?_,hu,?_⟩
  · exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  · intro x hx hd
    have h : IsUnit ((algebraMap (𝓞 K) (RingAt b)) x) := (IsLocalization.AtPrime.isUnit_to_map_iff (RingAt b) P x).mpr
      (show x ∉ Ideal.span {b} by rwa [Ideal.mem_span_singleton])
    exact hprime.not_isUnit (isUnit_of_dvd_one (hd.trans h.dvd))

end Fermat519.C19
end
end

section
/-! Genus-five interpolation, adapted from our verified 5p7 Part059. -/
section
namespace F519Half.CInterp
open Polynomial
variable {K : Type*} [Field K]

private theorem small {n : ℕ} (hn : 0 < n) (g : degreeLT K n) :
    (g.val).natDegree < n := by
  by_cases h : g.val = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp g.property)

private theorem ltFin (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private theorem aqFin (f : K[X]) : Module.finrank K (AdjoinRoot f) = f.natDegree :=
  finrank_quotient_span_eq_natDegree (f := f)

theorem interpolate {f u : K[X]} (hf : f.Monic) (hu : u.Monic) (s v : K[X])
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : f.natDegree + u.natDegree < a + (b + c)) :
    ∃ r q m : K[X], r.natDegree < a ∧ q.natDegree < b ∧ m.natDegree < c ∧
      f ∣ r - s * q ∧ u ∣ r - v * m ∧ ¬(r = 0 ∧ q = 0 ∧ m = 0) := by
  let _ := hf.finite_adjoinRoot
  let _ := hu.finite_adjoinRoot
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K a).toLinearMap
    (degreeLTEquiv K a).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
    (degreeLTEquiv K b).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K c).toLinearMap
    (degreeLTEquiv K c).injective
  let L : (degreeLT K a × degreeLT K b × degreeLT K c) →ₗ[K]
      (AdjoinRoot f × AdjoinRoot u) :=
    { toFun := fun z => (AdjoinRoot.mkₐ f (z.1.val - s * z.2.1.val),
                         AdjoinRoot.mkₐ u (z.1.val - v * z.2.2.val))
      map_add' := by
        intro x y
        ext <;> simp [mul_add] <;> ring
      map_smul' := by
        intro t x
        ext <;> simp [← smul_sub] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, aqFin, ltFin]
    exact hlt
  obtain ⟨⟨r,q,m⟩,hk,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hk
  refine ⟨r.val,q.val,m.val,small ha r,small hb q,small hc m,
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hz),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hz), ?_⟩
  rintro ⟨hr,hq,hm⟩
  exact hne (Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hq) (Subtype.ext hm)))

end F519Half.CInterp
end

section
namespace F519Half.CInterp
open Polynomial
variable {K : Type*} [Field K]


structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (18 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 10
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f.Monic) (hd : f.natDegree = 19) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((18+u.natDegree)/2 + 1) 10 ((u.natDegree-1)/2 + 1)
      (by omega) (by decide) (by omega) (by omega)
  have hdv : f*u ∣ r^2 - w*q^2 - f*m^2 := by
    apply hcop.mul_dvd
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hs
      simp only [map_sub, map_pow, hh, map_mul, hz, AdjoinRoot.mk_self]
      ring
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hv
      have hh' := AdjoinRoot.mk_eq_mk.mpr hp
      simp only [map_sub, map_pow, hh, map_mul, AdjoinRoot.mk_eq_zero.mpr hw, hh']
      ring
  have hn : r^2 - w*q^2 = f*m^2 := by
    by_contra hz'
    have hbig := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hz')
    rw [natDegree_mul hf.ne_zero hu.ne_zero, hd] at hbig
    have hh1 := natDegree_sub_le (r^2 - w*q^2) (f*m^2)
    have hh2 := natDegree_sub_le (r^2) (w*q^2)
    have hh3 := natDegree_mul_le (p := w) (q := q^2)
    have hh4 := natDegree_mul_le (p := f) (q := m^2)
    rw [natDegree_pow] at hh2
    rw [natDegree_pow, hwdeg] at hh3
    rw [natDegree_pow, hd] at hh4
    omega
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
    by_cases hm0 : m = 0
    · rw [hm0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      exact hne ⟨by by_contra hh; exact pow_ne_zero 2 hh hn, he, hm0⟩
    have ht := congrArg natDegree hn
    rw [natDegree_pow, natDegree_mul hf.ne_zero (pow_ne_zero _ hm0), hd, natDegree_pow] at ht
    omega
  exact ⟨⟨r,q,m,hq0,hr,hq,hm,hv,hn⟩⟩

end F519Half.CInterp
end
end
