import Conjectures.Goldbach.Anon16Fermat5p7.Part011
import Mathlib.RingTheory.Ideal.Colon

namespace F57Half.Overlap
open Polynomial GoodTwo LocalTwo Infinity
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem clearFinite (I L : Ideal Integral) (h : I.map ρ ≤ L.map ρ) :
    ∃ s : S, ∀ a ∈ I, s.val*a ∈ L := by
  let _ := integralNoetherian
  have hh : ∀ J : Ideal Integral, J.FG →
      (J.map ρ ≤ L.map ρ → ∃ s : S, ∀ a ∈ J, s.val*a ∈ L) := by
    apply Submodule.fg_induction
    · intro x hx
      have h1 : ρ x ∈ L.map ρ := hx (Ideal.mem_map_of_mem ρ
        (show x ∈ Ideal.span {x} from Ideal.subset_span (by simp)))
      obtain ⟨s,hs,h2⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S W L x).mp h1
      refine ⟨⟨s,hs⟩,?_⟩
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {x} from ha)
      change s*(x*b) ∈ L
      rw [←mul_assoc]
      exact L.mul_mem_right _ h2
    · intro J K _ _ hJ hK hsup
      obtain ⟨s,hs⟩ := hJ ((Ideal.map_mono le_sup_left).trans hsup)
      obtain ⟨u,hu⟩ := hK ((Ideal.map_mono le_sup_right).trans hsup)
      refine ⟨s*u,?_⟩
      intro a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      change (s.val*u.val)*(b+c) ∈ L
      rw [mul_add,mul_comm s.val u.val, mul_assoc u.val s.val b,mul_comm u.val s.val,mul_assoc]
      exact L.add_mem (L.mul_mem_left _ (hs b hb)) (L.mul_mem_left _ (hu c hc))
  exact hh I (IsNoetherian.noetherian I) h

theorem clearGenerator (I : Ideal Integral) (h : (I.map ρ).IsPrincipal) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ b ∈ I, a ∣ affine p*b := by
  let y := Submodule.IsPrincipal.generator (I.map ρ)
  have hy : y ∈ I.map ρ := Submodule.IsPrincipal.generator_mem _
  obtain ⟨⟨⟨a,ha⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff S W).mp hy
  have hI : I.map ρ = (Ideal.span {a}).map ρ := by
    rw [Ideal.map_span,Set.image_singleton]
    change y*ρ s=ρ a at he
    have hu : IsUnit (ρ s) := IsLocalization.map_units W s
    rw [←he,Ideal.span_singleton_mul_right_unit hu]
    exact (Ideal.span_singleton_generator _).symm
  obtain ⟨⟨b,⟨p,hp,rfl⟩⟩,hb⟩ := clearFinite I _ hI.le
  exact ⟨a,ha,p,hp,fun t ht => Ideal.mem_span_singleton.mp (hb t ht)⟩

theorem clearRational (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p ∈ polyUnits ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨b,hb,p,hp,hd⟩ := clearGenerator _ (principalAtInfinity I)
  refine ⟨inc b,hb,p,hp,?_⟩
  intro x hx
  obtain ⟨n,t,ht⟩ := denomChart x
  have ht' : t ∈ I.comap inc := by rw [Ideal.mem_comap,←ht];exact I.mul_mem_right _ hx
  have h := map_dvd inc (hd t ht')
  rw [map_mul,←ht,←mul_assoc] at h
  have hu : IsUnit (2:Rational) := by
    let _ := awayChart
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  exact (hu.pow n).dvd_mul_right.mp h

theorem clearInverse {D : Type*} [CommRing D] [IsDomain D] (I L : Ideal D) (a p d : D)
    (hd : d ≠ 0) (he : I*L=Ideal.span {d}) (ha : a ∈ I)
    (hp : ∀ x ∈ I, a ∣ p*x) :
    ∃ K : Ideal D, p ∈ K ∧ I*K=Ideal.span {a} := by
  let K := (Ideal.span {a}).colon (I : Set D)
  refine ⟨K, Submodule.mem_colon.mpr (fun x hx => Ideal.mem_span_singleton.mpr (hp _ hx)),?_⟩
  apply le_antisymm
  · rw [mul_comm,Ideal.mul_le]
    exact fun x hx y hy => Submodule.mem_colon.mp hx y hy
  · apply (Ideal.span_singleton_mul_left_mono (I:=Ideal.span {a}) (J:=I*K) hd).mp
    have hL : Ideal.span {a}*L ≤ Ideal.span {d} :=
      (Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem I).mpr ha) le_rfl).trans he.le
    have hh : Ideal.span {a}*L ≤ Ideal.span {d}*K := by
      intro x hx
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (hL hx)
      rw [Ideal.mem_span_singleton_mul]
      refine ⟨r,Submodule.mem_colon.mpr ?_,hr.symm⟩
      intro y hy
      have hz := Ideal.mul_mem_mul hx hy
      rw [mul_assoc,mul_comm L I,he,Ideal.span_singleton_mul_span_singleton,
        Ideal.mem_span_singleton,hr,mul_comm a,mul_assoc] at hz
      exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left hd).mp hz)
    calc
      _ = I*(Ideal.span {a}*L) := by rw [←he]; ring
      _ ≤ I*(Ideal.span {d}*K) := Ideal.mul_mono le_rfl hh
      _ = _ := by rw [mul_left_comm,mul_comm]

theorem unitLC {b : B} (hb : down b ≠ 0) : IsUnit b := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
  have ha : a ∈ M := by
    intro h
    apply hb
    apply (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mpr
    rw [mul_zero]
    exact h
  have hh : IsUnit (algebraMap ℤ B a) := IsLocalization.map_units B (⟨a,ha⟩ : M)
  rw [←IsLocalization.mk'_spec B a s] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem clearMonic (I : Ideal Rational) :
    ∃ a ∈ I, ∃ p : B[X], p.Monic ∧ ∀ x ∈ I, a ∣ inc (affine p)*x := by
  obtain ⟨a,ha,p,hp,hd⟩ := clearRational I
  obtain ⟨c,hc⟩ := (unitLC (b:=p.leadingCoeff) hp).exists_right_inv
  refine ⟨a,ha,p*C c,?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,hc]
  · intro t ht
    rw [map_mul,map_mul,mul_comm (inc (affine p)),mul_assoc]
    exact dvd_mul_of_dvd_right (hd t ht) _

theorem affineNe {p : B[X]} (hp : p.Monic) : inc (affine p) ≠ 0 := by
  intro h
  rw [←map_zero inc] at h
  exact hp.ne_zero (congrArg QuadraticAlgebra.re (incInj h))

theorem normalizeIdeal (I : Ideal Rational) (hi : I ≠ ⊥) :
    ∃ (J : Ideal Rational) (p : B[X]) (a : Rational),
      p.Monic ∧ inc (affine p) ∈ J ∧ a ≠ 0 ∧
      Ideal.span {a}*J = Ideal.span {inc (affine p)}*I := by
  let _ := rationalDomain
  obtain ⟨a,ha,p,hp,hd⟩ := clearMonic I
  let r := inc (affine p)
  have hn : a ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro t ht
    have hu := hd t ht
    rw [e,zero_dvd_iff] at hu
    exact (mul_eq_zero.mp hu).resolve_left (affineNe hp)
  let J := (Ideal.span {r}*I).colon {a}
  refine ⟨J,p,a,hp,?_,hn,?_⟩
  · exact Submodule.mem_colon_singleton.mpr (Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩)
  · apply Ideal.ext
    intro t
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mul_comm a z]
      exact Submodule.mem_colon_singleton.mp hz
    · intro ht
      obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp ht
      obtain ⟨b,hb⟩ := hd x hx
      refine ⟨b,Submodule.mem_colon_singleton.mpr ?_,hb.symm⟩
      change b*a ∈ Ideal.span {inc (affine p)}*I
      rw [mul_comm b a,←hb]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩

end
end F57Half.Overlap
