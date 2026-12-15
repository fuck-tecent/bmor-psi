import Conjectures.Goldbach.Anon16Fermat5p19.K19Complete
import Conjectures.Goldbach.Anon16Fermat5p19.K19Algebra

namespace Fermat519.NormCert
open NumberField Polynomial Algebra
open scoped nonZeroDivisors

theorem pure_root_mod_prime {p : ℕ} [fp : Fact p.Prime] (h : p % 19 ≠ 1) :
    ∃ r : ZMod p, r^19 = 2 := by
  by_cases hz : (2 : ZMod p) = 0
  · exact ⟨0,by rw [hz,zero_pow (by decide : 19 ≠ 0)]⟩
  have hc : Nat.Coprime (Nat.card (ZMod p)ˣ) 19 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card,Nat.coprime_comm]
    apply (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr
    intro hd
    have he : 1 ≡ p [MOD 19] := (Nat.modEq_iff_dvd' fp.out.one_lt.le).mpr hd
    exact h he.symm
  obtain ⟨u,hu⟩ := (powCoprime hc).surjective (Units.mk0 2 hz)
  exact ⟨u,congrArg Units.val hu⟩

private theorem int_root_test {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {b : A} (hb : b^19=2) {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^19=2) :
    aeval r (minpoly ℤ b) = 0 := by
  let f : ℤ[X] := X^19-C 2
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible f := by
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mpr
    rw [show f=X^19-C 2 from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_ofNat]
    exact binomial_irred
  have hf : aeval b f = 0 := by
    rw [show f=X^19-C 2 from rfl,map_sub,map_pow,aeval_X,hb,aeval_C,map_ofNat,sub_self]
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (integral_generator hb) hf
  have hu : IsUnit q := (hi.isUnit_or_isUnit hq).resolve_left (fun h => by
    have hh := h.map (aeval b)
    rw [minpoly.aeval] at hh
    exact not_isUnit_zero hh)
  have hz : aeval r f = 0 := by
    rw [show f=X^19-C 2 from rfl,map_sub,map_pow,aeval_X,hr,aeval_C,map_ofNat,sub_self]
  rw [hq,map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right (hu.map (aeval r)).ne_zero

variable {K : Type*} [Field K] [NumberField K]
theorem degree_one_of_root (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2)
    {p : ℕ} [fp : Fact p.Prime] (hp : p < 8192) {r : ZMod p} (hr : r^19=2) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm=p := by
  obtain ⟨pb,hd',hgen⟩ := basis_of_root hd hb
  obtain ⟨u,hv,hu,hz⟩ := finite_field_coverage r hr (by rw [ZMod.card];omega)
  rw [ZMod.card] at hu
  obtain ⟨hpos,hval⟩ := witness_norm pb hd' b hgen hb u hv
  let B := ℤ[b]
  let g : PowerBasis ℤ B := Algebra.adjoin.powerBasis' (integral_generator hb)
  have hg : algebraMap B (𝓞 K) g.gen = b := by
    change ((Algebra.adjoin.powerBasis' (integral_generator hb)).gen.val : 𝓞 K) = b
    rw [Algebra.adjoin.powerBasis'_gen]
  have hi : Function.Injective (algebraMap B (𝓞 K)) := Subtype.coe_injective
  have hg' : g.gen^19=2 := by apply hi;rw [map_pow,hg,hb,map_ofNat]
  let φ : B →+* ZMod p := (g.lift r (int_root_test hg' hr)).toRingHom
  have hφ : φ g.gen=r := g.lift_gen _ _
  have hker : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hInt : Algebra.IsIntegral B (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  obtain ⟨P,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S:=𝓞 K) (RingHom.ker φ) (by
      intro x hx
      have hx' : x=0 := hi ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      exact hx' ▸ Ideal.zero_mem _)
  have hPp : p ∣ P.absNorm := by
    have hm : (P.absNorm : B) ∈ P.under B := by
      rw [Ideal.mem_under,map_natCast]
      exact P.absNorm_mem
    rw [he,RingHom.mem_ker,map_natCast] at hm
    exact (ZMod.natCast_eq_zero_iff _ _).mp hm
  have hw : valAt g.gen u.2 ∈ P.under B := by
    rw [he,RingHom.mem_ker,valAt_map,hφ,hz]
  rw [Ideal.mem_under,valAt_map,hg] at hw
  have hn := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hw)
  rw [Ideal.absNorm_span_singleton,hval] at hn
  exact ⟨P,hP,((Nat.le_of_dvd hpos hn).trans hu).antisymm (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun h0 => by rw [h0,zero_dvd_iff] at hn; exact hpos.ne' hn)) hPp)⟩

theorem small_degree_one (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2)
    {p : ℕ} (fp : p.Prime) (hp : p < 8192) (h : p % 19 ≠ 1) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm=p := by
  have hfp : Fact p.Prime := ⟨fp⟩
  obtain ⟨r,hr⟩ := pure_root_mod_prime h
  exact degree_one_of_root hd hb hp hr

open IsDedekindDomain
abbrev NeededPrime := {p : ℕ // p.Prime ∧ p < 8192 ∧ p % 19 ≠ 1}

theorem selected_small_spectrum (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2) :
    ∃ f : NeededPrime ↪ HeightOneSpectrum (𝓞 K),
      (∀ p, (f p).asIdeal.absNorm=p.val) ∧
      ∀ p, ClassGroup.mk0 ⟨(f p).asIdeal,mem_nonZeroDivisors_of_ne_zero (f p).ne_bot⟩ = 1 := by
  have hi (p : NeededPrime) : ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.absNorm=p.val := by
    obtain ⟨P,hP,hN⟩ := small_degree_one hd hb p.property.1 p.property.2.1 p.property.2.2
    have h0 : P ≠ ⊥ := fun h0 => p.property.1.ne_zero
      (hN.symm.trans (h0 ▸ Ideal.absNorm_bot))
    exact ⟨⟨P,hP,h0⟩,hN⟩
  choose f hf using hi
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    rw [←hf p,←hf q,he]
  refine ⟨⟨f,hinj⟩,hf,?_⟩
  intro p
  obtain ⟨pb,hd',hgen⟩ := basis_of_root hd hb
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  exact small_principal pb hd' b hgen hb _ (f p).ne_bot (f p).isPrime
    ((hf p).trans_lt p.property.2.1)
end Fermat519.NormCert
