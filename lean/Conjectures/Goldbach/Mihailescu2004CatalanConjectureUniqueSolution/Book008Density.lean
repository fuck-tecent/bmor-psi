import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book007Thaine

-- Catalan.Thaine.IntegralUnitDescent
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma exists_integral_unit_of_field_image
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (u : (𝓞 L)ˣ) (x : F) (hx : algebraMap F L x = ((u : 𝓞 L) : L)) :
    ∃ v : (𝓞 F)ˣ, ((v : 𝓞 F) : F) = x ∧
      Units.map (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom v = u := by
  letI : IsScalarTower ℤ F L :=
    IsScalarTower.of_algebraMap_eq (fun z => by simp)
  have hxi : IsIntegral ℤ x := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L) (x := x)).mp
    rw [hx]
    exact (u : 𝓞 L).isIntegral_coe
  have hxinv : algebraMap F L x⁻¹ = (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) := by
    rw [map_inv₀, hx]
    exact (map_units_inv (algebraMap (𝓞 L) L) u).symm
  have hxii : IsIntegral ℤ x⁻¹ := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L) (x := x⁻¹)).mp
    rw [hxinv]
    exact ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L).isIntegral_coe
  have hx0 : x ≠ 0 := by
    intro hzero
    have hu0 : ((u : 𝓞 L) : L) = 0 := by rw [← hx, hzero, map_zero]
    exact (Units.map (algebraMap (𝓞 L) L).toMonoidHom u).ne_zero hu0
  let v : (𝓞 F)ˣ :=
    { val := ⟨x, hxi⟩
      inv := ⟨x⁻¹, hxii⟩
      val_inv := RingOfIntegers.ext (mul_inv_cancel₀ hx0)
      inv_val := RingOfIntegers.ext (inv_mul_cancel₀ hx0) }
  refine ⟨v, rfl, ?_⟩
  apply Units.ext
  apply RingOfIntegers.ext
  exact hx

end Catalan.Thaine
end
end


-- Catalan.Thaine.MixedRootUnits
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma primitiveRoot_sub_one_isUnit
    (K : Type*) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hn : 2 < n) (hnpp : ∀ r : ℕ, r.Prime → ∀ k : ℕ, r ^ k ≠ n)
    (z : K) (hz : IsPrimitiveRoot z n) :
    IsUnit (hz.toInteger - 1) := by
  have hnpos : 0 < n := by omega
  have hzi : IsPrimitiveRoot hz.toInteger n := hz.toInteger_isPrimitiveRoot
  have hroot : (Polynomial.cyclotomic n (𝓞 K)).IsRoot hz.toInteger :=
    hzi.isRoot_cyclotomic hnpos
  have heval : Polynomial.eval 1 (Polynomial.cyclotomic n (𝓞 K)) = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow (fun {r} hr k => hnpp r hr k)
  have hdvdneg : hz.toInteger - 1 ∣ (-1 : 𝓞 K) := by
    have h := Polynomial.sub_dvd_eval_sub hz.toInteger 1
      (Polynomial.cyclotomic n (𝓞 K))
    change Polynomial.eval hz.toInteger (Polynomial.cyclotomic n (𝓞 K)) = 0 at hroot
    simpa only [hroot, heval, zero_sub] using h
  exact isUnit_of_dvd_one (dvd_neg.mp hdvdneg)

lemma primitive_roots_difference_isUnit
    (K : Type*) [Field K] [NumberField K]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell) :
    IsUnit (hz.toInteger - hw.toInteger) := by
  have hcop : p.Coprime ell := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    rcases (Nat.dvd_prime (Fact.out : ell.Prime)).mp hdiv with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hpe h
  have hprod : IsPrimitiveRoot (z * w⁻¹) (p * ell) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    have hzorder : orderOf z = p := (IsPrimitiveRoot.iff_orderOf).mp hz
    have hworder : orderOf w = ell := (IsPrimitiveRoot.iff_orderOf).mp hw
    have hwinvorder : orderOf w⁻¹ = ell :=
      (IsPrimitiveRoot.iff_orderOf).mp hw.inv
    have hcop' : (orderOf z).Coprime (orderOf w⁻¹) := by
      rw [hzorder, hwinvorder]
      exact hcop
    calc
      orderOf (z * w⁻¹) = orderOf z * orderOf w⁻¹ :=
        (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop'
      _ = p * ell := by
        rw [hzorder, hwinvorder]
  have hprimepow : ∀ r : ℕ, r.Prime → ∀ k : ℕ, r ^ k ≠ p * ell := by
    intro r hr k hk
    have hpdiv : p ∣ r ^ k := by
      rw [hk]
      exact dvd_mul_right p ell
    have heldiv : ell ∣ r ^ k := by
      rw [hk]
      exact dvd_mul_left ell p
    have hpdiv' : p ∣ r := (Fact.out : p.Prime).dvd_of_dvd_pow hpdiv
    have heldiv' : ell ∣ r := (Fact.out : ell.Prime).dvd_of_dvd_pow heldiv
    rcases (Nat.dvd_prime hr).mp hpdiv' with hpone | hpr
    · exact (Fact.out : p.Prime).ne_one hpone
    rcases (Nat.dvd_prime hr).mp heldiv' with hellone | hrell
    · exact (Fact.out : ell.Prime).ne_one hellone
    exact hpe (hpr.trans hrell.symm)
  have hprodunit : IsUnit ((hprod.toInteger) - 1) :=
    primitiveRoot_sub_one_isUnit K (p * ell) (by
      have hp2 := (Fact.out : p.Prime).two_le
      have hell2 := (Fact.out : ell.Prime).two_le
      nlinarith) hprimepow (z * w⁻¹) hprod
  have hwunit : IsUnit hw.toInteger := hw.toInteger_isPrimitiveRoot.isUnit
    (Fact.out : ell.Prime).ne_zero
  have hfactor : hz.toInteger - hw.toInteger =
      (hprod.toInteger - 1) * hw.toInteger := by
    apply RingOfIntegers.coe_injective
    change z - w = (z * w⁻¹ - 1) * w
    have hw0 : w ≠ 0 := hw.ne_zero (Fact.out : ell.Prime).ne_zero
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one, one_mul]
  rw [hfactor]
  exact hprodunit.mul hwunit

end Catalan.Thaine
end
end


-- Catalan.Thaine.MixedEpsilonUnit
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma exists_mixed_epsilon_unit
    (K : Type*) [Field K] [NumberField K]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell)
    (a : (ZMod p)ˣ) (m : ℤ) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) =
      z ^ m * (z ^ (a : ZMod p).val - w) / (z - w) := by
  have hza : IsPrimitiveRoot (z ^ (a : ZMod p).val) p :=
    hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hnum := primitive_roots_difference_isUnit K p ell hpe _ w hza hw
  have hden := primitive_roots_difference_isUnit K p ell hpe z w hz hw
  have hzunit := hz.toInteger_isPrimitiveRoot.isUnit (Fact.out : p.Prime).ne_zero
  let uz : (𝓞 K)ˣ := hzunit.unit
  let un : (𝓞 K)ˣ := hnum.unit
  let ud : (𝓞 K)ˣ := hden.unit
  have huz : ((uz : 𝓞 K) : K) = z := by
    rw [show (uz : 𝓞 K) = hz.toInteger from hzunit.unit_spec]
    rfl
  have hun : ((un : 𝓞 K) : K) = z ^ (a : ZMod p).val - w := by
    rw [show (un : 𝓞 K) = hza.toInteger - hw.toInteger from hnum.unit_spec]
    rfl
  have hud : ((ud : 𝓞 K) : K) = z - w := by
    rw [show (ud : 𝓞 K) = hz.toInteger - hw.toInteger from hden.unit_spec]
    rfl
  refine ⟨uz ^ m * un / ud, ?_⟩
  change ((Units.map (algebraMap (𝓞 K) K).toMonoidHom
    (uz ^ m * un / ud) : Kˣ) : K) = _
  rw [map_div, map_mul, map_zpow]
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.coe_map]
  change ((uz : 𝓞 K) : K) ^ m * ((un : 𝓞 K) : K) / ((ud : 𝓞 K) : K) = _
  rw [huz, hun, hud]

end Catalan.Thaine
end
end


-- Catalan.Thaine.Normalization
section
noncomputable section
namespace Catalan.Thaine

def normalizedHalf (p : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  (((1 - (a : ZMod p)) * (2 : ZMod p)⁻¹) : ZMod p).val

lemma normalizedHalf_congruence (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a : (ZMod p)ˣ) :
    (p : ℤ) ∣ 2 * (normalizedHalf p a : ℤ) + ((a : ZMod p).val : ℤ) - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hp2 h
  push_cast
  simp only [normalizedHalf, ZMod.natCast_zmod_val]
  field_simp [htwo]
  ring

lemma normalizedHalf_root {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ)
    (z : K) (hz : IsPrimitiveRoot z p) :
    z ^ (2 * (normalizedHalf p a : ℤ) + ((a : ZMod p).val : ℤ) - 1) = 1 :=
  (hz.zpow_eq_one_iff_dvd _).mpr (normalizedHalf_congruence p hp2 a)

def normalizedEpsilon {K : Type*} [Field K]
    (p : ℕ) (a : (ZMod p)ˣ) (z w : K) : K :=
  z ^ normalizedHalf p a * (z ^ (a : ZMod p).val - w) / (z - w)

def normalizedCircularValue {K : Type*} [Field K]
    (p : ℕ) (a : (ZMod p)ˣ) (z : K) : K := normalizedEpsilon p a z 1

lemma normalizedCircularValue_eq {K : Type*} [Field K]
    (p : ℕ) (a : (ZMod p)ˣ) (z : K) :
    normalizedCircularValue p a z =
      z ^ normalizedHalf p a * (1 - z ^ (a : ZMod p).val) / (1 - z) := by
  unfold normalizedCircularValue normalizedEpsilon
  rw [← neg_sub 1 (z ^ (a : ZMod p).val), ← neg_sub 1 z,
    mul_neg, neg_div_neg_eq]

lemma exists_normalized_epsilon_unit
    (K : Type*) [Field K] [NumberField K]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell)
    (a : (ZMod p)ˣ) :
    ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) = normalizedEpsilon p a z w := by
  simpa only [normalizedEpsilon, zpow_natCast] using
    exists_mixed_epsilon_unit K p ell hpe z w hz hw a (normalizedHalf p a : ℤ)

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormalizedPair
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def normalizedPair {K : Type*} [Field K]
    (p : ℕ) (a : (ZMod p)ˣ) (z w : K) : K :=
  normalizedEpsilon p a z w * normalizedEpsilon p a z w⁻¹

lemma normalizedEpsilon_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (p : ℕ) (a : (ZMod p)ˣ) (z w : K) :
    f (normalizedEpsilon p a z w) = normalizedEpsilon p a (f z) (f w) := by
  simp only [normalizedEpsilon, map_div₀, map_mul, map_sub, map_pow]

lemma normalizedPair_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (p : ℕ) (a : (ZMod p)ˣ) (z w : K) :
    f (normalizedPair p a z w) = normalizedPair p a (f z) (f w) := by
  simp only [normalizedPair, map_mul, normalizedEpsilon_map, map_inv₀]

lemma normalizedPair_inverse_root {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : w ≠ 0) :
    normalizedPair p a z⁻¹ w = normalizedPair p a z w := by
  simpa only [normalizedPair, normalizedEpsilon, zpow_natCast] using
    epsilon_pair_inverse_root z w (hz.ne_zero (Fact.out : p.Prime).ne_zero) hw
      (a : ZMod p).val (normalizedHalf p a : ℤ) (normalizedHalf_root p hp2 a z hz)

lemma normalizedCircularValue_inverse_root {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ)
    (z : K) (hz : IsPrimitiveRoot z p) :
    normalizedCircularValue p a z⁻¹ = normalizedCircularValue p a z := by
  simpa only [normalizedCircularValue, normalizedEpsilon, zpow_natCast, inv_one] using
    epsilon_inverse_root z 1 (hz.ne_zero (Fact.out : p.Prime).ne_zero) one_ne_zero
      (a : ZMod p).val (normalizedHalf p a : ℤ) (normalizedHalf_root p hp2 a z hz)

lemma normalizedPair_fixed {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : w ≠ 0)
    (sigma : K →+* K) (hzsigma : sigma z = z⁻¹) (hwsigma : sigma w = w) :
    sigma (normalizedPair p a z w) = normalizedPair p a z w := by
  rw [normalizedPair_map, hzsigma, hwsigma, normalizedPair_inverse_root p hp2 a z w hz hw]

lemma exists_normalized_pair_unit
    (K : Type*) [Field K] [NumberField K]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell)
    (a : (ZMod p)ˣ) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = normalizedPair p a z w := by
  obtain ⟨u, hu⟩ := exists_normalized_epsilon_unit K p ell hpe z w hz hw a
  obtain ⟨v, hv⟩ := exists_normalized_epsilon_unit K p ell hpe z w⁻¹ hz hw.inv a
  refine ⟨u * v, ?_⟩
  change ((u : 𝓞 K) : K) * ((v : 𝓞 K) : K) = _
  rw [hu, hv]
  rfl

lemma exists_auxiliary_normalized_unit
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (a : (ZMod p)ˣ) :
    ∃ eta : (𝓞 (A3.Bsub p ell))ˣ,
      algebraMap (A3.Bsub p ell) (mixedExtension p ell)
          ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) =
        normalizedPair p a (mixedPRoot p ell) (mixedEllRoot p ell) := by
  have hp : p.Prime := Fact.out
  have hell : ell.Prime := Fact.out
  have hz : IsPrimitiveRoot (mixedPRoot p ell) p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec p hp.pos
  have hwb : IsPrimitiveRoot (auxiliaryRoot p ell) ell := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec ell hell.pos
  have hw : IsPrimitiveRoot (mixedEllRoot p ell) ell :=
    hwb.map_of_injective (algebraMap (A3.Bsub p ell) (mixedExtension p ell)).injective
  obtain ⟨u, hu⟩ := exists_normalized_pair_unit (mixedExtension p ell) p ell hpe
    (mixedPRoot p ell) (mixedEllRoot p ell) hz hw a
  obtain ⟨tau, htau, _, hfixed⟩ := exists_mixed_involution p ell hp2 hpe
  have hwtau : tau (mixedEllRoot p ell) = mixedEllRoot p ell :=
    tau.commutes (auxiliaryRoot p ell)
  have hufixed : tau ((u : 𝓞 (mixedExtension p ell)) : mixedExtension p ell) =
      ((u : 𝓞 (mixedExtension p ell)) : mixedExtension p ell) := by
    rw [hu]
    exact normalizedPair_fixed p hp2 a (mixedPRoot p ell) (mixedEllRoot p ell)
      hz (hw.ne_zero hell.ne_zero) tau.toRingEquiv.toRingHom htau hwtau
  obtain ⟨x, hx⟩ := (hfixed _).mp hufixed
  obtain ⟨eta, heta, _⟩ := exists_integral_unit_of_field_image
    (A3.Bsub p ell) (mixedExtension p ell) u x hx
  exact ⟨eta, (congrArg (algebraMap (A3.Bsub p ell) (mixedExtension p ell)) heta).trans
    (hx.trans hu)⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormalizedNorm
section
noncomputable section
namespace Catalan.Thaine

lemma normalizedEpsilon_norm_one
    (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime]
    [IsCyclotomicExtension {ell} F L] (hdegree : Module.finrank F L = ell - 1)
    (hp2 : p ≠ 2) (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (z : F) (hz : IsPrimitiveRoot z p) (a : (ZMod p)ˣ)
    (w : L) (hw : IsPrimitiveRoot w ell) :
    Algebra.norm F (normalizedEpsilon p a (algebraMap F L z) w) = 1 := by
  have hnorm := norm_mixed_epsilon F L ell hdegree w hw z
    (a : ZMod p).val (normalizedHalf p a : ℤ)
  have hfactor := epsilon_norm_factor_eq_one F p ell z hz a (normalizedHalf p a : ℤ)
    (normalizedHalf_root p hp2 a z hz) hell
  simpa only [normalizedEpsilon, zpow_natCast] using hnorm.trans hfactor

lemma normalizedPair_norm_one
    (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime]
    [IsCyclotomicExtension {ell} F L] (hdegree : Module.finrank F L = ell - 1)
    (hp2 : p ≠ 2) (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (z : F) (hz : IsPrimitiveRoot z p) (a : (ZMod p)ˣ)
    (w : L) (hw : IsPrimitiveRoot w ell) :
    Algebra.norm F (normalizedPair p a (algebraMap F L z) w) = 1 := by
  rw [normalizedPair, map_mul,
    normalizedEpsilon_norm_one F L p ell hdegree hp2 hell z hz a w hw,
    normalizedEpsilon_norm_one F L p ell hdegree hp2 hell z hz a w⁻¹ hw.inv, one_mul]

end Catalan.Thaine
end
end


-- Catalan.Thaine.AuxiliaryNormOne
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma auxiliary_normalized_unit_norm_one
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p])) (a : (ZMod p)ˣ)
    (eta : (𝓞 (A3.Bsub p ell))ˣ)
    (heta : algebraMap (A3.Bsub p ell) (mixedExtension p ell)
        ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) =
      normalizedPair p a (mixedPRoot p ell) (mixedEllRoot p ell)) :
    Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 := by
  have actualNormCyclotomic : IsCyclotomicExtension {ell}
      (mixedPrimeField p ell) (mixedExtension p ell) :=
    mixedExtension_overPrime_isCyclotomic p ell hp2 hpe
  have actualNormFinite : FiniteDimensional (mixedPrimeField p ell) (mixedExtension p ell) :=
    IsCyclotomicExtension.finiteDimensional {ell} (mixedPrimeField p ell) (mixedExtension p ell)
  have hzE : IsPrimitiveRoot (mixedPRoot p ell) p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec p (Fact.out : p.Prime).pos
  have hz : IsPrimitiveRoot (mixedPrimeGenerator p ell) p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact hzE
  have hwB : IsPrimitiveRoot (auxiliaryRoot p ell) ell := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos
  have hw : IsPrimitiveRoot (mixedEllRoot p ell) ell :=
    hwB.map_of_injective (algebraMap (A3.Bsub p ell) (mixedExtension p ell)).injective
  apply (algebraMap (A3.F p) (mixedPrimeField p ell)).injective
  rw [map_one, ← mixedPrime_norm_compat p ell hp2 hpe, heta]
  exact normalizedPair_norm_one (mixedPrimeField p ell) (mixedExtension p ell) p ell
    (mixedExtension_overPrime_finrank p ell hp2 hpe) hp2 hell
    (mixedPrimeGenerator p ell) hz a (mixedEllRoot p ell) hw

lemma exists_auxiliary_norm_one_unit
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p])) (a : (ZMod p)ˣ) :
    ∃ eta : (𝓞 (A3.Bsub p ell))ˣ,
      algebraMap (A3.Bsub p ell) (mixedExtension p ell)
          ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) =
        normalizedPair p a (mixedPRoot p ell) (mixedEllRoot p ell) ∧
      Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 := by
  obtain ⟨eta, heta⟩ := exists_auxiliary_normalized_unit p ell hp2 hpe a
  exact ⟨eta, heta, auxiliary_normalized_unit_norm_one p ell hp2 hpe hell a eta heta⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormalizedResidue
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma normalized_epsilon_residue
    (K k : Type*) [Field K] [NumberField K] [Field k]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] [CharP k ell] (hpe : p ≠ ell)
    (f : 𝓞 K →+* k) (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell)
    (a : (ZMod p)ˣ) (u c : (𝓞 K)ˣ)
    (hu : ((u : 𝓞 K) : K) = normalizedEpsilon p a z w)
    (hc : ((c : 𝓞 K) : K) = normalizedCircularValue p a z) :
    f (u : 𝓞 K) = f (c : 𝓞 K) := by
  let hpow : ℕ := normalizedHalf p a
  let aval : ℕ := (a : ZMod p).val
  have hzw : z - w ≠ 0 := by
    intro h
    apply hpe
    have hzw' : z = w := sub_eq_zero.mp h
    calc
      p = orderOf z := (IsPrimitiveRoot.iff_orderOf.mp hz).symm
      _ = orderOf w := by rw [hzw']
      _ = ell := IsPrimitiveRoot.iff_orderOf.mp hw
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (Fact.out : p.Prime).one_lt)
  have huf : ((u : 𝓞 K) : K) * (z - w) =
      z ^ hpow * (z ^ aval - w) := by
    have hu' : ((u : 𝓞 K) : K) =
        z ^ hpow * (z ^ aval - w) / (z - w) := by
      simpa [normalizedEpsilon, hpow, aval] using hu
    exact (eq_div_iff hzw).mp hu'
  have hcf : ((c : 𝓞 K) : K) * (z - 1) =
      z ^ hpow * (z ^ aval - 1) := by
    have hc' : ((c : 𝓞 K) : K) =
        z ^ hpow * (z ^ aval - 1) / (z - 1) := by
      simpa [normalizedCircularValue, normalizedEpsilon, hpow, aval] using hc
    exact (eq_div_iff hz1).mp hc'
  have hzi : IsPrimitiveRoot hz.toInteger p := hz.toInteger_isPrimitiveRoot
  have hwi : IsPrimitiveRoot hw.toInteger ell := hw.toInteger_isPrimitiveRoot
  have hzbar : f hz.toInteger ≠ 1 := by
    intro hred
    have hsum : ∑ i ∈ Finset.range p, hz.toInteger ^ i = 0 := by
      have h := geom_sum_mul hz.toInteger p
      rw [hzi.pow_eq_one, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (hzi.ne_one (Fact.out : p.Prime).one_lt))
    have h := congrArg f hsum
    apply CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : p.Prime) hpe.symm
    simpa only [map_sum, map_pow, hred, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h
  have hwbar : f hw.toInteger = 1 := by
    have hpowbar : f hw.toInteger ^ ell = 1 := by
      have h := congrArg f hwi.pow_eq_one
      simpa only [map_pow, map_one] using h
    have hzero : (f hw.toInteger - 1) ^ ell = 0 := by
      rw [sub_pow_char, hpowbar]
      simp
    exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : ell.Prime).ne_zero).mp hzero)
  have hufO : (u : 𝓞 K) * (hz.toInteger - hw.toInteger) =
      hz.toInteger ^ hpow * (hz.toInteger ^ aval - hw.toInteger) := by
    apply RingOfIntegers.coe_injective
    change ((u : 𝓞 K) : K) * (z - w) = z ^ hpow * (z ^ aval - w)
    exact huf
  have hcfO : (c : 𝓞 K) * (hz.toInteger - 1) =
      hz.toInteger ^ hpow * (hz.toInteger ^ aval - 1) := by
    apply RingOfIntegers.coe_injective
    change ((c : 𝓞 K) : K) * (z - 1) = z ^ hpow * (z ^ aval - 1)
    exact hcf
  have hufk := congrArg f hufO
  have hcfk := congrArg f hcfO
  have hufk' : f (u : 𝓞 K) * (f hz.toInteger - f hw.toInteger) =
      f hz.toInteger ^ hpow * (f hz.toInteger ^ aval - f hw.toInteger) := by
    simpa only [map_mul, map_sub, map_pow] using hufk
  have hcfk' : f (c : 𝓞 K) * (f hz.toInteger - 1) =
      f hz.toInteger ^ hpow * (f hz.toInteger ^ aval - 1) := by
    simpa only [map_mul, map_sub, map_pow, map_one] using hcfk
  have hufk'' : f (u : 𝓞 K) * (f hz.toInteger - 1) =
      f hz.toInteger ^ hpow * (f hz.toInteger ^ aval - 1) := by
    simpa only [hwbar] using hufk'
  have hEq : f (u : 𝓞 K) * (f hz.toInteger - 1) =
      f (c : 𝓞 K) * (f hz.toInteger - 1) := by
    calc
      _ = f hz.toInteger ^ hpow * (f hz.toInteger ^ aval - 1) := hufk''
      _ = _ := hcfk'.symm
  exact (mul_right_cancel₀ (sub_ne_zero.mpr hzbar)) hEq

lemma normalized_pair_residue
    (K k : Type*) [Field K] [NumberField K] [Field k]
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] [CharP k ell] (hpe : p ≠ ell)
    (f : 𝓞 K →+* k) (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w ell)
    (a : (ZMod p)ˣ) (u c : (𝓞 K)ˣ)
    (hu : ((u : 𝓞 K) : K) = normalizedPair p a z w)
    (hc : ((c : 𝓞 K) : K) = normalizedCircularValue p a z) :
    f (u : 𝓞 K) = f (c : 𝓞 K) ^ 2 := by
  obtain ⟨u₁, hu₁⟩ := exists_normalized_epsilon_unit K p ell hpe z w hz hw a
  obtain ⟨u₂, hu₂⟩ := exists_normalized_epsilon_unit K p ell hpe z w⁻¹ hz hw.inv a
  have hc' : ((c : 𝓞 K) : K) = normalizedEpsilon p a z 1 := by
    simpa only [normalizedCircularValue] using hc
  have h₁ := normalized_epsilon_residue K k p ell hpe f z w hz hw a u₁ c hu₁ hc'
  have h₂ := normalized_epsilon_residue K k p ell hpe f z w⁻¹ hz hw.inv a u₂ c hu₂ hc'
  have huu : u = u₁ * u₂ := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    change ((u : 𝓞 K) : K) = ((u₁ * u₂ : (𝓞 K)ˣ) : 𝓞 K)
    change ((u : 𝓞 K) : K) = ((u₁ : 𝓞 K) : K) * ((u₂ : 𝓞 K) : K)
    rw [hu, hu₁, hu₂]
    rfl
  rw [huu]
  change f ((u₁ : 𝓞 K) * (u₂ : 𝓞 K)) = f (c : 𝓞 K) ^ 2
  rw [map_mul, h₁, h₂]
  ring

end Catalan.Thaine
end
end


-- Catalan.Thaine.AuxiliaryResidue
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma auxiliary_normalized_unit_residue
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell) (a : (ZMod p)ˣ)
    (c : (𝓞 (A3.F p))ˣ)
    (hc : algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) =
      normalizedCircularValue p a (A3.primitiveRoot p))
    (eta : (𝓞 (A3.Bsub p ell))ˣ)
    (heta : algebraMap (A3.Bsub p ell) (mixedExtension p ell)
        ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) =
      normalizedPair p a (mixedPRoot p ell) (mixedEllRoot p ell))
    (P : Ideal (𝓞 (A3.Bsub p ell))) (hP : P.IsMaximal) (hellP : (ell : 𝓞 (A3.Bsub p ell)) ∈ P) :
    (eta : 𝓞 (A3.Bsub p ell)) -
      algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) ((c ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) ∈ P := by
  have auxiliaryResidueBaseMax : P.IsMaximal := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (mixedExtension p ell)) P
  have auxiliaryResidueTopMax : Q.IsMaximal := hQ
  have auxiliaryResidueLiesOver : Q.LiesOver P := hQP
  let k := 𝓞 (mixedExtension p ell) ⧸ Q
  let auxiliaryResidueField : Field k := Ideal.Quotient.field Q
  have hellQ : (ell : 𝓞 (mixedExtension p ell)) ∈ Q := by
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver Q P (ell : 𝓞 (A3.Bsub p ell))).mp hellP
  have hellzero : (ell : k) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hellQ)
  have auxiliaryResidueChar : CharP k ell :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : ell.Prime)).mpr hellzero
  let uE : (𝓞 (mixedExtension p ell))ˣ :=
    Units.map (algebraMap (𝓞 (A3.Bsub p ell)) (𝓞 (mixedExtension p ell))).toMonoidHom eta
  let cE : (𝓞 (mixedExtension p ell))ˣ :=
    Units.map (algebraMap (𝓞 (A3.F p)) (𝓞 (mixedExtension p ell))).toMonoidHom c
  have huE : ((uE : 𝓞 (mixedExtension p ell)) : mixedExtension p ell) =
      normalizedPair p a (mixedPRoot p ell) (mixedEllRoot p ell) := heta
  have hcE : ((cE : 𝓞 (mixedExtension p ell)) : mixedExtension p ell) =
      normalizedCircularValue p a (mixedPRoot p ell) := by
    apply (algebraMap (mixedExtension p ell) A3.Omega).injective
    change algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) = _
    rw [hc]
    simp only [normalizedCircularValue, normalizedEpsilon_map, map_one]
    rfl
  have hz : IsPrimitiveRoot (mixedPRoot p ell) p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec p (Fact.out : p.Prime).pos
  have hwB : IsPrimitiveRoot (auxiliaryRoot p ell) ell := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos
  have hw : IsPrimitiveRoot (mixedEllRoot p ell) ell :=
    hwB.map_of_injective (algebraMap (A3.Bsub p ell) (mixedExtension p ell)).injective
  have hres := normalized_pair_residue (mixedExtension p ell) k p ell hpe
    (Ideal.Quotient.mk Q) (mixedPRoot p ell) (mixedEllRoot p ell) hz hw a uE cE huE hcE
  have hdiff : (uE : 𝓞 (mixedExtension p ell)) - (cE : 𝓞 (mixedExtension p ell)) ^ 2 ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_pow, hres, sub_self]
  change algebraMap (𝓞 (A3.Bsub p ell)) (𝓞 (mixedExtension p ell)) (eta : 𝓞 (A3.Bsub p ell)) -
    (algebraMap (𝓞 (A3.F p)) (𝓞 (mixedExtension p ell)) (c : 𝓞 (A3.F p))) ^ 2 ∈ Q at hdiff
  apply (Ideal.mem_of_liesOver Q P _).mpr
  simpa only [map_sub, Units.val_pow_eq_pow_val, map_pow,
    ← IsScalarTower.algebraMap_apply (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) (𝓞 (mixedExtension p ell))]
    using hdiff

lemma exists_auxiliary_unit_for_generator
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p])) (a : (ZMod p)ˣ)
    (c : (𝓞 (A3.F p))ˣ)
    (hc : algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) =
      normalizedCircularValue p a (A3.primitiveRoot p)) :
    ∃ eta : (𝓞 (A3.Bsub p ell))ˣ,
      Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 ∧
      ∀ P : Ideal (𝓞 (A3.Bsub p ell)), P.IsMaximal → (ell : 𝓞 (A3.Bsub p ell)) ∈ P →
        (eta : 𝓞 (A3.Bsub p ell)) -
          algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) ((c ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) ∈ P := by
  obtain ⟨eta, heta, hnorm⟩ := exists_auxiliary_norm_one_unit p ell hp2 hpe hell a
  exact ⟨eta, hnorm, fun P hP hellP =>
    auxiliary_normalized_unit_residue p ell hpe a c hc eta heta P hP hellP⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularValueUnit
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma exists_normalized_circular_unit
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (z : K) (hz : IsPrimitiveRoot z p) (a : (ZMod p)ˣ) :
    ∃ c : (𝓞 K)ˣ, ((c : 𝓞 K) : K) = normalizedCircularValue p a z := by
  have hp : p.Prime := Fact.out
  have circularValueNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hroot : IsUnit hz.toInteger := hz.toInteger_isPrimitiveRoot.isUnit hp.ne_zero
  have hsum : IsUnit ((Finset.range (a : ZMod p).val).sum
      fun i => hz.toInteger ^ i) :=
    hz.toInteger_isPrimitiveRoot.geom_sum_isUnit hp.two_le (ZMod.val_coe_unit_coprime a)
  obtain ⟨c, hc⟩ := (hroot.pow (normalizedHalf p a)).mul hsum
  refine ⟨c, ?_⟩
  have hvalue : ((c : 𝓞 K) : K) =
      z ^ normalizedHalf p a * (Finset.range (a : ZMod p).val).sum (fun i => z ^ i) := by
    rw [hc]
    simp only [map_mul, map_pow, map_sum]
    rfl
  rw [hvalue]
  unfold normalizedCircularValue normalizedEpsilon
  apply (eq_div_iff (sub_ne_zero.mpr (hz.ne_one hp.one_lt))).mpr
  rw [mul_assoc, geom_sum_mul]

end Catalan.Thaine
end
end


-- Catalan.Thaine.RealCircularUnit
section
open NumberField
noncomputable section
namespace Catalan.Thaine

private lemma realCircular_eq_or_inv_of_trace_eq
    {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x + x⁻¹ = y + y⁻¹) : x = y ∨ x = y⁻¹ := by
  have hfactor : (x - y) * (x - y⁻¹) = 0 := by
    calc
      _ = x * (x + x⁻¹ - (y + y⁻¹)) := by field_simp; ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

lemma exists_real_circular_unit
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    ∃ c : (𝓞 (A3.F p))ˣ,
      algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) =
        normalizedCircularValue p a (A3.primitiveRoot p) := by
  have hp : p.Prime := Fact.out
  have realCircularGaloisB : IsGalois (A3.F p) (A3.Bsub p p) :=
    A3.isGalois_Bsub p p hp.pos
  have hz : IsPrimitiveRoot (auxiliaryRoot p p) p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec p hp.pos
  have hz0 : auxiliaryRoot p p ≠ 0 := hz.ne_zero hp.ne_zero
  obtain ⟨u, hu⟩ := exists_normalized_circular_unit (A3.Bsub p p) p (auxiliaryRoot p p) hz a
  have hfixed : ∀ sigma : A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p,
      sigma ((u : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
        ((u : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) := by
    intro sigma
    let t : A3.F p :=
      ⟨A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹,
        IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have ht : algebraMap (A3.F p) (A3.Bsub p p) t =
        auxiliaryRoot p p + (auxiliaryRoot p p)⁻¹ := by
      apply Subtype.ext
      rfl
    have htrace : sigma (auxiliaryRoot p p) + (sigma (auxiliaryRoot p p))⁻¹ =
        auxiliaryRoot p p + (auxiliaryRoot p p)⁻¹ := by
      calc
        _ = sigma (auxiliaryRoot p p + (auxiliaryRoot p p)⁻¹) := by rw [map_add, map_inv₀]
        _ = _ := by rw [← ht, sigma.commutes]
    have hmap : sigma (normalizedCircularValue p a (auxiliaryRoot p p)) =
        normalizedCircularValue p a (sigma (auxiliaryRoot p p)) := by
      simp only [normalizedCircularValue, normalizedEpsilon, map_div₀, map_mul,
        map_sub, map_pow, map_one]
    rw [hu, hmap]
    rcases realCircular_eq_or_inv_of_trace_eq (sigma (auxiliaryRoot p p)) (auxiliaryRoot p p)
        ((map_ne_zero sigma).mpr hz0) hz0 htrace with hsigma | hsigma
    · rw [hsigma]
    · rw [hsigma, normalizedCircularValue_inverse_root p hp2 a (auxiliaryRoot p p) hz]
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := A3.F p)
    (((u : 𝓞 (A3.Bsub p p)) : A3.Bsub p p))).mpr hfixed
  obtain ⟨c, hc, _⟩ := exists_integral_unit_of_field_image
    (A3.F p) (A3.Bsub p p) u x hx
  refine ⟨c, ?_⟩
  rw [hc]
  calc
    algebraMap (A3.F p) A3.Omega x =
        algebraMap (A3.Bsub p p) A3.Omega (algebraMap (A3.F p) (A3.Bsub p p) x) :=
      (IsScalarTower.algebraMap_apply (A3.F p) (A3.Bsub p p) A3.Omega x).symm
    _ = algebraMap (A3.Bsub p p) A3.Omega
        (normalizedCircularValue p a (auxiliaryRoot p p)) := by rw [hx, hu]
    _ = normalizedCircularValue p a (A3.primitiveRoot p) := by
      simp only [normalizedCircularValue, normalizedEpsilon, map_div₀, map_mul,
        map_sub, map_pow, map_one]
      rfl

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularClosure
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def realCircularUnits (p : ℕ) : Subgroup (𝓞 (A3.F p))ˣ :=
  Subgroup.closure {u | u = -1 ∨ ∃ a : (ZMod p)ˣ,
    algebraMap (A3.F p) A3.Omega ((u : 𝓞 (A3.F p)) : A3.F p) =
      normalizedCircularValue p a (A3.primitiveRoot p)}

lemma exists_real_circular_generator
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    ∃ c : (𝓞 (A3.F p))ˣ, c ∈ realCircularUnits p ∧
      algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) =
        normalizedCircularValue p a (A3.primitiveRoot p) := by
  obtain ⟨c, hc⟩ := exists_real_circular_unit p hp2 a
  exact ⟨c, Subgroup.subset_closure (Or.inr ⟨a, hc⟩), hc⟩

private lemma quotient_units_eq_iff
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Ideal S) (u : Sˣ) (v : Rˣ) :
    Units.map (Ideal.Quotient.mk P).toMonoidHom u =
      Units.map ((Ideal.Quotient.mk P).comp f).toMonoidHom v ↔
      (u : S) - f (v : R) ∈ P := by
  rw [Units.ext_iff]
  change Ideal.Quotient.mk P (u : S) = Ideal.Quotient.mk P (f (v : R)) ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _

lemma auxiliary_norm_unit
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]))
    (d : (𝓞 (A3.F p))ˣ) (hd : d ∈ realCircularUnits p) :
    ∃ eta : (𝓞 (A3.Bsub p ell))ˣ,
      Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 ∧
      ∀ P : Ideal (𝓞 (A3.Bsub p ell)), P.IsMaximal → (ell : 𝓞 (A3.Bsub p ell)) ∈ P →
        (eta : 𝓞 (A3.Bsub p ell)) -
          algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)) ((d ^ 2 : (𝓞 (A3.F p))ˣ) : 𝓞 (A3.F p)) ∈ P := by
  let S : Subgroup (𝓞 (A3.F p))ˣ :=
    { carrier := {d | ∃ eta : (𝓞 (A3.Bsub p ell))ˣ,
        Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1 ∧
        ∀ P : Ideal (𝓞 (A3.Bsub p ell)), P.IsMaximal → (ell : 𝓞 (A3.Bsub p ell)) ∈ P →
          Units.map (Ideal.Quotient.mk P).toMonoidHom eta =
            Units.map ((Ideal.Quotient.mk P).comp
              (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell)))).toMonoidHom (d ^ 2)}
      one_mem' := by
        refine ⟨1, by simp, ?_⟩
        intro P hP hellP
        simp
      mul_mem' := by
        rintro a b ⟨eta, heta, ha⟩ ⟨theta, htheta, hb⟩
        refine ⟨eta * theta, ?_, ?_⟩
        · change Algebra.norm (A3.F p)
            (((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) *
              ((theta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell)) = 1
          rw [map_mul, heta, htheta, one_mul]
        · intro P hP hellP
          simpa only [map_mul, mul_pow] using congrArg₂ (· * ·) (ha P hP hellP) (hb P hP hellP)
      inv_mem' := by
        rintro a ⟨eta, heta, ha⟩
        refine ⟨eta⁻¹, ?_, ?_⟩
        · change Algebra.norm (A3.F p)
            (algebraMap (𝓞 (A3.Bsub p ell)) (A3.Bsub p ell)
              ((eta⁻¹ : (𝓞 (A3.Bsub p ell))ˣ) : 𝓞 (A3.Bsub p ell))) = 1
          simp only [map_units_inv, Algebra.norm_inv, heta, inv_one]
        · intro P hP hellP
          simpa only [map_inv, inv_pow] using congrArg Inv.inv (ha P hP hellP) }
  have hle : realCircularUnits p ≤ S := by
    apply (Subgroup.closure_le S).2
    intro c hc
    rcases hc with rfl | ⟨a, ha⟩
    · refine ⟨1, by simp, ?_⟩
      intro P hP hellP
      simp
    · obtain ⟨eta, heta, hres⟩ := exists_auxiliary_unit_for_generator p ell hp2 hpe hell a c ha
      refine ⟨eta, heta, ?_⟩
      intro P hP hellP
      exact (quotient_units_eq_iff
        (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell))) P eta (c ^ 2)).mpr (hres P hP hellP)
  obtain ⟨eta, heta, hres⟩ := hle hd
  refine ⟨eta, heta, ?_⟩
  intro P hP hellP
  exact (quotient_units_eq_iff
    (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p ell))) P eta (d ^ 2)).mp (hres P hP hellP)

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularImageComparison
section
open NumberField
noncomputable section
namespace Catalan.Thaine

private lemma comparison_root_index
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (z w : K) (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p) :
    ∃ a : (ZMod p)ˣ, w = z ^ (a : ZMod p).val := by
  have instComparisonIndexNeP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, hi, hcop, hpow⟩ := hz.isPrimitiveRoot_iff.mp hw
  refine ⟨ZMod.unitOfCoprime i hcop, ?_⟩
  simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hi] using hpow.symm

private lemma comparison_pow_mul_index
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (z : K) (hz : IsPrimitiveRoot z p) (a b : (ZMod p)ˣ) :
    z ^ ((a * b : (ZMod p)ˣ) : ZMod p).val =
      (z ^ (a : ZMod p).val) ^ (b : ZMod p).val := by
  have instComparisonPowNeP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Units.val_mul, ZMod.val_mul, ← pow_mul]
  exact (pow_eq_pow_mod _ hz.pow_eq_one).symm

private lemma comparison_ratio_unit
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z p) (a b : (ZMod p)ˣ) :
    ∃ u : (𝓞 K)ˣ, u ∈ Circular.circularUnits p K ∧
      ((u : 𝓞 K) : K) = (1 - z ^ (a : ZMod p).val) / (1 - z ^ (b : ZMod p).val) := by
  obtain ⟨c, hc⟩ := comparison_root_index p (ζ p K) z (ζ_spec p K) hz
  obtain ⟨u, hu⟩ := Circular.exists_ratio_unit p K (c * a) (c * b)
  refine ⟨u, Subgroup.subset_closure (Or.inr ⟨c * a, c * b, hu⟩), ?_⟩
  rw [hu, comparison_pow_mul_index p (ζ p K) (ζ_spec p K),
    comparison_pow_mul_index p (ζ p K) (ζ_spec p K), ← hc]

private lemma comparison_root_unit
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (z : K) (hz : IsPrimitiveRoot z p) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = z ∧ u ∈ NumberField.Units.torsion K := by
  have hp : p.Prime := Fact.out
  have hunit : IsUnit hz.toInteger := hz.toInteger_isPrimitiveRoot.isUnit hp.ne_zero
  let u : (𝓞 K)ˣ := hunit.unit
  have hu : (u : 𝓞 K) = hz.toInteger := hunit.unit_spec
  refine ⟨u, ?_, ?_⟩
  · rw [hu]
    exact hz.coe_toInteger
  · change IsOfFinOrder u
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨p, hp.pos, ?_⟩
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, Units.val_one] using hz.toInteger_isPrimitiveRoot.pow_eq_one

private lemma comparison_real_generator_image
    (p : ℕ) (a : (ZMod p)ˣ) (c : (𝓞 (A3.F p))ˣ)
    (hc : algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) =
      normalizedCircularValue p a (A3.primitiveRoot p)) :
    ((literalRealUnitMap p c : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
      normalizedCircularValue p a (auxiliaryRoot p p) := by
  apply (algebraMap (A3.Bsub p p) A3.Omega).injective
  change algebraMap (A3.F p) A3.Omega ((c : 𝓞 (A3.F p)) : A3.F p) = _
  rw [hc]
  simp only [normalizedCircularValue, normalizedEpsilon_map, map_one]
  rfl

private lemma comparison_class_mul {A : Type*} [CommGroup A] (q : ℕ) (a b : A) :
    UnitQuotient.powerClass q (a * b) = UnitQuotient.powerClass q a + UnitQuotient.powerClass q b := rfl

private lemma comparison_class_inv {A : Type*} [CommGroup A] (q : ℕ) (a : A) :
    UnitQuotient.powerClass q a⁻¹ = -UnitQuotient.powerClass q a := rfl

private lemma comparison_real_mem_full
    (p : ℕ) [Fact p.Prime] (c : (𝓞 (A3.F p))ˣ) (hc : c ∈ realCircularUnits p) :
    literalRealUnitMap p c ∈ literalFullCircularUnits p := by
  have instComparisonRealCyclotomic : IsCyclotomicExtension {p} ℚ (A3.Bsub p p) :=
    literalFullCyclotomic p
  let z := auxiliaryRoot p p
  have hz : IsPrimitiveRoot z p :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (A3.primitiveRoot_spec p (Fact.out : p.Prime).pos)
  obtain ⟨Z, hZ, hZT⟩ := comparison_root_unit p (A3.Bsub p p) z hz
  have hZfull : Z ∈ literalFullCircularUnits p :=
    Subgroup.subset_closure (Or.inl hZT)
  have hle : realCircularUnits p ≤ (literalFullCircularUnits p).comap (literalRealUnitMap p) := by
    apply (Subgroup.closure_le _).2
    intro d hd
    rcases hd with rfl | ⟨a, ha⟩
    · change literalRealUnitMap p (-1) ∈ literalFullCircularUnits p
      have hneg : literalRealUnitMap p (-1) = -1 := by
        apply Units.ext
        simp [literalRealUnitMap]
      rw [hneg]
      apply Subgroup.subset_closure
      left
      change IsOfFinOrder (-1 : (𝓞 (A3.Bsub p p))ˣ)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
    · obtain ⟨r, hr, hrval⟩ := comparison_ratio_unit p (A3.Bsub p p) z hz a 1
      have hprod : literalRealUnitMap p d = Z ^ normalizedHalf p a * r := by
        apply Units.ext
        apply RingOfIntegers.ext
        change ((literalRealUnitMap p d : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
          ((Z : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) ^ normalizedHalf p a *
            ((r : 𝓞 (A3.Bsub p p)) : A3.Bsub p p)
        rw [comparison_real_generator_image p a d ha, hZ, hrval, normalizedCircularValue_eq]
        simp only [Units.val_one, ZMod.val_one, pow_one]
        rw [mul_div_assoc]
      change literalRealUnitMap p d ∈ literalFullCircularUnits p
      rw [hprod]
      exact (literalFullCircularUnits p).mul_mem ((literalFullCircularUnits p).pow_mem hZfull _) hr
  exact hle hc

lemma full_real_circular_powerImage
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Submodule.map (literalRealPowerMap p q)
      (UnitQuotient.powerImage ((𝓞 (A3.F p))ˣ) q (realCircularUnits p)) =
      UnitQuotient.powerImage ((𝓞 (A3.Bsub p p))ˣ) q (literalFullCircularUnits p) := by
  have instComparisonCyclotomic : IsCyclotomicExtension {p} ℚ (A3.Bsub p p) :=
    literalFullCyclotomic p
  have hp : p.Prime := Fact.out
  let T := Submodule.map (literalRealPowerMap p q)
    (UnitQuotient.powerImage ((𝓞 (A3.F p))ˣ) q (realCircularUnits p))
  change T = _
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨d, hd, rfl⟩ := (UnitQuotient.mem_powerImage_iff _ _ _ _).mp hx
    apply (UnitQuotient.mem_powerImage_iff _ _ _ _).mpr
    exact ⟨literalRealUnitMap p d, comparison_real_mem_full p d hd, rfl⟩
  · let S : Subgroup (𝓞 (A3.Bsub p p))ˣ :=
      { carrier := {u | UnitQuotient.powerClass q u ∈ T}
        one_mem' := by
          change (0 : UnitQuotient.PowerQuotient (𝓞 (A3.Bsub p p))ˣ q) ∈ T
          exact T.zero_mem
        mul_mem' := by
          intro a b ha hb
          change UnitQuotient.powerClass q (a * b) ∈ T
          rw [comparison_class_mul]
          exact T.add_mem ha hb
        inv_mem' := by
          intro a ha
          change UnitQuotient.powerClass q a⁻¹ ∈ T
          rw [comparison_class_inv]
          exact T.neg_mem ha }
    have htor (u : (𝓞 (A3.Bsub p p))ˣ) (hu : u ∈ NumberField.Units.torsion (A3.Bsub p p)) :
        UnitQuotient.powerClass q u = 0 := by
      change (QuotientGroup.mk u : (𝓞 (A3.Bsub p p))ˣ ⧸
        UnitQuotient.qPowers (𝓞 (A3.Bsub p p))ˣ q) = 1
      exact (QuotientGroup.eq_one_iff u).mpr
        (UnitQuotient.torsion_le_qPowers p (A3.Bsub p p) q hpq hq2 hu)
    let z := auxiliaryRoot p p
    have hz : IsPrimitiveRoot z p :=
      IsPrimitiveRoot.coe_submonoidClass_iff.mp (A3.primitiveRoot_spec p hp.pos)
    let valB : (𝓞 (A3.Bsub p p))ˣ →* A3.Bsub p p :=
      (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom.comp
        (Units.coeHom (𝓞 (A3.Bsub p p)))
    have hvalinj : Function.Injective valB := by
      intro a b h
      apply Units.ext
      apply RingOfIntegers.ext
      exact h
    obtain ⟨Z, hZ, hZT⟩ := comparison_root_unit p (A3.Bsub p p) z hz
    change valB Z = z at hZ
    obtain ⟨j, hj⟩ := comparison_root_index p z (ζ p (A3.Bsub p p)) hz (ζ_spec p (A3.Bsub p p))
    have hfull : literalFullCircularUnits p ≤ S := by
      apply (Subgroup.closure_le S).2
      intro u hu
      rcases hu with huT | ⟨a, b, huval⟩
      · change UnitQuotient.powerClass q u ∈ T
        rw [htor u huT]
        exact T.zero_mem
      · let a' := j * a
        let b' := j * b
        have hza : ζ p (A3.Bsub p p) ^ (a : ZMod p).val = z ^ (a' : ZMod p).val := by
          rw [hj]
          exact (comparison_pow_mul_index p z hz j a).symm
        have hzb : ζ p (A3.Bsub p p) ^ (b : ZMod p).val = z ^ (b' : ZMod p).val := by
          rw [hj]
          exact (comparison_pow_mul_index p z hz j b).symm
        obtain ⟨ca, hca, hcaOmega⟩ := exists_real_circular_generator p hp2 a'
        obtain ⟨cb, hcb, hcbOmega⟩ := exists_real_circular_generator p hp2 b'
        have hcaB : valB (literalRealUnitMap p ca) = normalizedCircularValue p a' z :=
          comparison_real_generator_image p a' ca hcaOmega
        have hcbB : valB (literalRealUnitMap p cb) = normalizedCircularValue p b' z :=
          comparison_real_generator_image p b' cb hcbOmega
        have hd : ca / cb ∈ realCircularUnits p := (realCircularUnits p).div_mem hca hcb
        let tor : (𝓞 (A3.Bsub p p))ˣ := Z ^ normalizedHalf p b' / Z ^ normalizedHalf p a'
        have htorT : tor ∈ NumberField.Units.torsion (A3.Bsub p p) :=
          (NumberField.Units.torsion (A3.Bsub p p)).div_mem
            ((NumberField.Units.torsion (A3.Bsub p p)).pow_mem hZT _)
            ((NumberField.Units.torsion (A3.Bsub p p)).pow_mem hZT _)
        have htorval : valB tor = z ^ normalizedHalf p b' / z ^ normalizedHalf p a' := by
          simp only [tor, map_div, map_pow, hZ]
        have huB : valB u = (1 - z ^ (a' : ZMod p).val) / (1 - z ^ (b' : ZMod p).val) := by
          change ((u : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) = _
          rw [huval, hza, hzb]
        have huEq : u = tor * literalRealUnitMap p (ca / cb) := by
          apply hvalinj
          simp only [map_mul, map_div, htorval, hcaB, hcbB, huB, normalizedCircularValue_eq]
          have hz0 : z ≠ 0 := hz.ne_zero hp.ne_zero
          have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (hz.ne_one hp.one_lt).symm
          have hdenb : 1 - z ^ (b' : ZMod p).val ≠ 0 := sub_ne_zero.mpr
            ((hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime b')).ne_one hp.one_lt).symm
          field_simp [hz0, hden, hdenb]
        have hiT : UnitQuotient.powerClass q (literalRealUnitMap p (ca / cb)) ∈ T := by
          refine ⟨UnitQuotient.powerClass q (ca / cb), ?_, rfl⟩
          exact (UnitQuotient.mem_powerImage_iff _ _ _ _).mpr ⟨ca / cb, hd, rfl⟩
        change UnitQuotient.powerClass q u ∈ T
        rw [huEq, comparison_class_mul, htor tor htorT, zero_add]
        exact hiT
    intro y hy
    obtain ⟨u, hu, rfl⟩ := (UnitQuotient.mem_powerImage_iff _ _ _ _).mp hy
    exact hfull hu

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralPowerInjection
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma literal_real_unit_powerMap_injective
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Injective (literalRealPowerMap p q) := by
  have literalPowerInjectionFullCyclotomic :
      IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p
  have literalPowerInjectionRelativeGalois : IsGalois (A3.F p) (A3.Bsub p p) :=
    A3.isGalois_Bsub p p (Fact.out : p.Prime).pos
  have hmapinj : Function.Injective (literalRealUnitMap p) := by
    intro u v huv
    apply Units.ext
    apply RingOfIntegers.ext
    apply (algebraMap (A3.F p) (A3.Bsub p p)).injective
    exact congrArg (fun w : (𝓞 (A3.Bsub p p))ˣ => ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p)) huv
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  induction c using QuotientGroup.induction_on with
  | _ u =>
    change literalRealPowerMap p q (UnitQuotient.powerClass q u) = 0 at hc
    rw [literalRealPowerMap, UnitQuotient.powerMap_apply] at hc
    have hu : literalRealUnitMap p u ∈ UnitQuotient.qPowers (𝓞 (A3.Bsub p p))ˣ q := by
      apply (QuotientGroup.eq_one_iff _).mp
      exact congrArg Additive.toMul hc
    obtain ⟨w, hw⟩ := hu
    have hwField : ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) ^ q =
        algebraMap (A3.F p) (A3.Bsub p p) ((u : 𝓞 (A3.F p)) : A3.F p) := by
      have h := congrArg
        (fun y : (𝓞 (A3.Bsub p p))ˣ => ((y : 𝓞 (A3.Bsub p p)) : A3.Bsub p p)) hw
      change ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) ^ q =
        algebraMap (A3.F p) (A3.Bsub p p) ((u : 𝓞 (A3.F p)) : A3.F p) at h
      exact h
    let wField : (A3.Bsub p p)ˣ :=
      Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom w
    have hfixed : ∀ tau : A3.Bsub p p ≃ₐ[A3.F p] A3.Bsub p p,
        tau ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
          ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) := by
      intro tau
      have hpow : (Units.map tau.toRingEquiv.toRingHom.toMonoidHom wField) ^ q = wField ^ q := by
        apply Units.ext
        change tau ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) ^ q =
          ((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) ^ q
        rw [← map_pow, hwField, tau.commutes]
      have hunit := unit_pow_injective p (A3.Bsub p p) q hpq hq2 hpow
      exact congrArg (fun y : (A3.Bsub p p)ˣ => (y : A3.Bsub p p)) hunit
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := A3.F p)
      (((w : 𝓞 (A3.Bsub p p)) : A3.Bsub p p))).mpr hfixed
    obtain ⟨v, _, hv⟩ := exists_integral_unit_of_field_image
      (A3.F p) (A3.Bsub p p) w x hx
    have hvmap : literalRealUnitMap p v = w := hv
    have hvpow : v ^ q = u := hmapinj (by rw [map_pow, hvmap]; exact hw)
    change (QuotientGroup.mk u : (𝓞 (A3.F p))ˣ ⧸ UnitQuotient.qPowers (𝓞 (A3.F p))ˣ q) = 1
    exact (QuotientGroup.eq_one_iff u).mpr ⟨v, hvpow⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralRestrictionAction
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma literal_real_unit_action_compat
    (p : ℕ) [Fact p.Prime]
    (g : A3.Bsub p p ≃ₐ[ℚ] A3.Bsub p p) (u : (𝓞 (A3.F p))ˣ) :
    literalRealUnitMap p (Circular.unitAction p (A3.F p) (literalRestriction p g) u) =
      Circular.unitAction p (A3.Bsub p p) g (literalRealUnitMap p u) := by
  have hmapO (x : 𝓞 (A3.F p)) :
      ((algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p p)) x : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
        algebraMap (A3.F p) (A3.Bsub p p) (x : A3.F p) := by
    change ((NumberField.RingOfIntegers.mapRingHom
      (algebraMap (A3.F p) (A3.Bsub p p)) x : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) = _
    rw [NumberField.RingOfIntegers.mapRingHom_apply]
  apply Units.ext
  apply RingOfIntegers.coe_injective
  calc
    ((literalRealUnitMap p (Circular.unitAction p (A3.F p)
      (literalRestriction p g) u) : 𝓞 (A3.Bsub p p)) : A3.Bsub p p) =
        algebraMap (A3.F p) (A3.Bsub p p)
          ((Circular.unitAction p (A3.F p) (literalRestriction p g) u : 𝓞 (A3.F p)) : A3.F p) := by
      rw [literalRealUnitMap, Units.coe_map]
      exact hmapO _
    _ = g (algebraMap (A3.F p) (A3.Bsub p p) (u : A3.F p)) := by
      rw [Circular.unitAction_coe]
      exact literalRestriction_commutes p g (u : A3.F p)
    _ = ((Circular.unitAction p (A3.Bsub p p) g (literalRealUnitMap p u) :
          𝓞 (A3.Bsub p p)) : A3.Bsub p p) := by
      rw [Circular.unitAction_coe, literalRealUnitMap, Units.coe_map]
      exact congrArg g (hmapO (u : 𝓞 (A3.F p))).symm

lemma literal_integralUnitPow_compat
    (p : ℕ) [Fact p.Prime] (u : (𝓞 (A3.F p))ˣ) (Theta : R p (A3.Bsub p p)) :
    literalRealUnitMap p
      (UnitModule.integralUnitPow p (A3.F p) u (literalRestrictionRing p Theta)) =
      UnitModule.integralUnitPow p (A3.Bsub p p) (literalRealUnitMap p u) Theta := by
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · simp only [UnitModule.integralUnitPow_zero, map_zero, map_one]
  · intro A B hA hB
    simp only [map_add, UnitModule.integralUnitPow_add, map_mul, hA, hB]
  · intro g m
    simp only [UnitModule.integralUnitPow_single, literalRestrictionRing,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      map_zpow, literal_real_unit_action_compat]

end Catalan.Thaine
end
end


-- Catalan.Thaine.RealUnitAnnihilator
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def realUnitAnnihilator (p q : ℕ) (Theta : R p (A3.F p)) : Prop :=
  ∀ u : (𝓞 (A3.F p))ˣ,
    UnitQuotient.powerClass q (UnitModule.integralUnitPow p (A3.F p) u Theta) ∈
      UnitQuotient.powerImage ((𝓞 (A3.F p))ˣ) q (realCircularUnits p)

lemma realUnitAnnihilator_iff_circular_powerClass
    (p q : ℕ) (Theta : R p (A3.F p)) :
    realUnitAnnihilator p q Theta ↔
      ∀ u : (𝓞 (A3.F p))ˣ, ∃ d : (𝓞 (A3.F p))ˣ, d ∈ realCircularUnits p ∧
        UnitQuotient.powerClass q d =
          UnitQuotient.powerClass q (UnitModule.integralUnitPow p (A3.F p) u Theta) := by
  simp only [realUnitAnnihilator, UnitQuotient.mem_powerImage_iff]

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralAnnihilatorReflection
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma literalFullUnitAnnihilator_restrict
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Theta : R p (A3.Bsub p p)) (hTheta : literalFullUnitAnnihilator p q Theta) :
    realUnitAnnihilator p q (literalRestrictionRing p Theta) := by
  intro u
  have hfull := hTheta (literalRealUnitMap p u)
  rw [← literal_integralUnitPow_compat p u Theta] at hfull
  change literalRealPowerMap p q
    (UnitQuotient.powerClass q
      (UnitModule.integralUnitPow p (A3.F p) u (literalRestrictionRing p Theta))) ∈
    UnitQuotient.powerImage ((𝓞 (A3.Bsub p p))ˣ) q (literalFullCircularUnits p) at hfull
  rw [← full_real_circular_powerImage p q hp2 hpq hq2] at hfull
  obtain ⟨z, hz, heq⟩ := Submodule.mem_map.mp hfull
  have hsame := literal_real_unit_powerMap_injective p q hpq hq2 heq
  rwa [hsame] at hz

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralClassRepresentation
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def literalClassRepresentation (p q : ℕ) [Fact p.Prime] :
    Representation (ZMod q) (G p (A3.Bsub p p))
      (UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q) :=
  (classRepresentation (A3.F p) q).comp (literalRestriction p)

lemma literalClassRepresentation_reduce
    (p q : ℕ) [Fact p.Prime] (Theta : R p (A3.Bsub p p)) :
    (literalClassRepresentation p q).asAlgebraHom (Runge.reduceFull p (A3.Bsub p p) q Theta) =
      (classRepresentation (A3.F p) q).asAlgebraHom
        (Runge.reduceFull p (A3.F p) q (literalRestrictionRing p Theta)) := by
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · simp only [map_zero]
  · intro A B hA hB
    simp only [map_add, hA, hB]
  · intro g m
    simp only [literalRestrictionRing, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, Runge.reduceFull, MonoidAlgebra.mapRingHom_single,
      Int.coe_castRingHom, Representation.asAlgebraHom_single]
    rfl

end Catalan.Thaine
end
end


-- Catalan.Density.RealPrimeCongruence
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

private lemma primitive_reduction_ne_one
    (R E : Type*) [CommRing R] [IsDomain R] [Field E]
    (f : R →+* E) (n : ℕ) (hn : 1 < n) (hnE : (n : E) ≠ 0)
    (z : R) (hz : IsPrimitiveRoot z n) : f z ≠ 1 := by
  intro hred
  have hsum : (Finset.range n).sum (fun i => z ^ i) = 0 := by
    have h := geom_sum_mul z n
    rw [hz.pow_eq_one, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hz.ne_one hn))
  have h := congrArg f hsum
  apply hnE
  simpa only [map_sum, map_pow, hred, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h

private lemma eq_or_inv_of_trace_eq
    (E : Type*) [Field E] (a b : E) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a = b⁻¹ := by
  have hfactor : (a - b) * (a - b⁻¹) = 0 := by
    calc
      _ = a * (a + a⁻¹ - (b + b⁻¹)) := by field_simp; ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

lemma real_prime_congruence
    (p ell : ℕ) (hp : p.Prime) (hell : ell.Prime) (hpell : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (F p)))
    (hcard : Nat.card (𝓞 (F p) ⧸ v.asIdeal) = ell) :
    (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p]) := by
  classical
  let realPrimePNeZero : NeZero p := ⟨hp.ne_zero⟩
  let realPrimeEllFact : Fact ell.Prime := ⟨hell⟩
  let realPrimeOmegaAlgebraic : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  let E : IntermediateField (F p) Omega := IntermediateField.adjoin (F p) {primitiveRoot p}
  let realPrimeFiniteE : FiniteDimensional (F p) E := by
    dsimp only [E]
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.tower_top
  let realPrimeNumberFieldE : NumberField E := NumberField.of_module_finite (F p) E
  let z : E := ⟨primitiveRoot p, IntermediateField.subset_adjoin (F p) _ (by simp)⟩
  have hz : IsPrimitiveRoot z p := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact primitiveRoot_spec p hp.pos
  let zO : 𝓞 E := hz.toInteger
  let ziO : 𝓞 E := hz.inv.toInteger
  have hzO : IsPrimitiveRoot zO p := hz.toInteger_isPrimitiveRoot
  have hprod : zO * ziO = 1 := by
    apply RingOfIntegers.coe_injective
    change z * z⁻¹ = 1
    exact mul_inv_cancel₀ (hz.ne_zero hp.ne_zero)
  let t : F p := ⟨primitiveRoot p + (primitiveRoot p)⁻¹,
    IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  letI : IsScalarTower ℤ (F p) Omega := IsScalarTower.of_algebraMap_eq' rfl
  have htInt : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff
      (R := ℤ) (A := F p) (B := Omega) (x := t)).mp
    change IsIntegral ℤ (primitiveRoot p + (primitiveRoot p)⁻¹)
    exact ((primitiveRoot_spec p hp.pos).isIntegral hp.pos).add
      ((primitiveRoot_spec p hp.pos).inv.isIntegral hp.pos)
  let tO : 𝓞 (F p) := ⟨t, htInt⟩
  have htrace : algebraMap (𝓞 (F p)) (𝓞 E) tO = zO + ziO := by
    apply RingOfIntegers.coe_injective
    apply (algebraMap E Omega).injective
    rfl
  obtain ⟨P, hPmax, hPover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  let realPrimePMaximal : P.IsMaximal := hPmax
  let realPrimePLiesOver : P.LiesOver v.asIdeal := hPover
  let R := 𝓞 (F p) ⧸ v.asIdeal
  let S := 𝓞 E ⧸ P
  let realPrimeBaseField : Field R := Ideal.Quotient.field v.asIdeal
  let realPrimeTopField : Field S := Ideal.Quotient.field P
  let realPrimeResidueAlgebra : Algebra R S := inferInstance
  let realPrimeFiniteBase : Finite R := Nat.finite_of_card_ne_zero (hcard ▸ hell.ne_zero)
  let realPrimeFintypeBase : Fintype R := Fintype.ofFinite R
  have hcard' : Fintype.card R = ell := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hellR : (ell : R) = 0 := by
    simpa only [hcard'] using Nat.cast_card_eq_zero R
  have hellS : (ell : S) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap R S) hellR
  let realPrimeCharS : CharP S ell := (CharP.charP_iff_prime_eq_zero hell).mpr hellS
  have hpS : (p : S) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime S hp hpell.symm
  let red : 𝓞 E →+* S := Ideal.Quotient.mk P
  let b : S := red zO
  have hbpow : b ^ p = 1 := by
    dsimp only [b]
    rw [← map_pow, hzO.pow_eq_one, map_one]
  have hbne : b ≠ 1 := primitive_reduction_ne_one (𝓞 E) S red p hp.one_lt hpS zO hzO
  have hbprim : IsPrimitiveRoot b p := isPrimitiveRoot_of_mem_nthRootsFinset hp
    ((Polynomial.mem_nthRootsFinset hp.pos (1 : S)).mpr hbpow) hbne
  have hb0 : b ≠ 0 := hbprim.ne_zero hp.ne_zero
  have hzi : red ziO = b⁻¹ := by
    apply mul_left_cancel₀ hb0
    rw [mul_inv_cancel₀ hb0]
    change red zO * red ziO = 1
    rw [← map_mul, hprod, map_one]
  have htracebar : algebraMap R S (Ideal.Quotient.mk v.asIdeal tO) = b + b⁻¹ := by
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver P v.asIdeal, htrace, map_add, hzi]
  have htR : (Ideal.Quotient.mk v.asIdeal tO) ^ ell = Ideal.Quotient.mk v.asIdeal tO := by
    simpa only [Fintype.card_eq_nat_card, hcard] using
      FiniteField.pow_card (Ideal.Quotient.mk v.asIdeal tO)
  have htS : (b + b⁻¹) ^ ell = b + b⁻¹ := by
    have h := congrArg (algebraMap R S) htR
    simpa only [map_pow, htracebar] using h
  have htr : b ^ ell + (b ^ ell)⁻¹ = b + b⁻¹ := by
    rw [add_pow_char, inv_pow] at htS
    exact htS
  rcases eq_or_inv_of_trace_eq S (b ^ ell) b (pow_ne_zero ell hb0) hb0 htr with hpos | hneg
  · left
    have hpow : b ^ (ell - 1) = 1 := by
      apply mul_right_cancel₀ hb0
      rw [← pow_succ, Nat.sub_add_cancel hell.one_le, hpos, one_mul]
    exact ((Nat.modEq_iff_dvd' hell.one_le).mpr (hbprim.dvd_of_pow_eq_one (ell - 1) hpow)).symm
  · right
    have hpow : b ^ (ell + 1) = 1 := by rw [pow_succ, hneg, inv_mul_cancel₀ hb0]
    exact (hbprim.dvd_of_pow_eq_one (ell + 1) hpow).modEq_zero_nat

end Catalan.A3
end
end


-- Catalan.CaseOne.DualCharpoly
section
noncomputable section
namespace Catalan.UnitReduction

lemma dual_charpoly_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : V →ₗ[k] V) :
    (Module.Dual.transpose (R := k) T).charpoly = T.charpoly := by
  classical
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix (Module.Dual.transpose (R := k) T) b.dualBasis,
    LinearMap.toMatrix_transpose, Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix]

lemma representation_dual_charpoly {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    (ρ.dual g).charpoly = (ρ g⁻¹).charpoly := by
  rw [Representation.dual_apply, dual_charpoly_eq]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.ProjectiveRigidity
section
noncomputable section
namespace Catalan.UnitReduction

lemma cyclic_geometric_projective_rigidity
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) (n : ℕ) (hn : 2 < n)
    (hmin : minpoly F T = ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial F) ^ i)
    (v : V) (hcyc : Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial F) (Module.AEval' T) (Module.AEval'.of T v)))
    (k : ℕ) (hk : k < n) (a : F) (hscalar : (T ^ k) v = a • v) :
    k = 0 ∧ a = 1 := by
  classical
  let P : Polynomial F := Polynomial.X ^ k - Polynomial.C a
  let S : Polynomial F := ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial F) ^ i
  have hPv : P • Module.AEval'.of T v = 0 := by
    rw [show P = Polynomial.X ^ k - Polynomial.C a from rfl, sub_smul,
      Module.AEval'.X_pow_smul_of, Module.AEval.C_smul]
    change Module.AEval'.of T ((T ^ k) v) - a • Module.AEval'.of T v = 0
    rw [hscalar, map_smul, sub_self]
  have hzero : Polynomial.aeval T P = 0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨Q, hQ⟩ := hcyc (Module.AEval'.of T w)
    rw [LinearMap.toSpanSingleton_apply] at hQ
    have hPw : P • Module.AEval'.of T w = 0 := by
      rw [← hQ, smul_comm P Q _, hPv, smul_zero]
    have hh := congrArg (Module.AEval'.of T).symm hPw
    simpa only [Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply, map_zero,
      Module.End.smul_def, LinearMap.zero_apply] using hh
  have hdiv : S ∣ P := by
    change (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial F) ^ i) ∣ P
    rw [← hmin]
    exact minpoly.dvd F T hzero
  have hcoeff (j : ℕ) : S.coeff j = if j < n then 1 else 0 := by
    simp [S, Polynomial.coeff_X_pow]
  have hdegS : S.natDegree = n - 1 := by
    apply le_antisymm
    · dsimp only [S]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Polynomial.natDegree_X_pow]
      have hi' := Finset.mem_range.mp hi
      omega
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff, if_pos (by omega : n - 1 < n)]
      exact one_ne_zero
  have hmonicS : S.Monic := by
    change S.coeff S.natDegree = 1
    rw [hdegS, hcoeff, if_pos (by omega : n - 1 < n)]
  by_cases hP : P = 0
  · have hk0 : k = 0 := by
      by_contra hk0
      exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk0) a hP
    refine ⟨hk0, ?_⟩
    have he := congrArg (fun Q : Polynomial F => Q.coeff 0) hP
    have ha0 : (1 : F) - a = 0 := by simpa [P, hk0] using he
    exact (sub_eq_zero.mp ha0).symm
  · exfalso
    have hdegP : P.natDegree = k := Polynomial.natDegree_X_pow_sub_C a
    have hle : n - 1 ≤ k := by
      rw [← hdegS, ← hdegP]
      exact Polynomial.natDegree_le_of_dvd hdiv hP
    have hkn : k = n - 1 := by omega
    have hkpos : 0 < k := by omega
    have hmonicP : P.Monic := Polynomial.monic_X_pow_sub_C a hkpos.ne'
    have heq : P = S := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hmonicS hmonicP hdiv (by rw [hdegP, hdegS, hkn])
    have hp1 : P.coeff 1 = 0 := by
      have h1k : 1 ≠ k := by omega
      simp [P, Polynomial.coeff_X_pow, h1k]
    have hs1 : S.coeff 1 = 1 := by rw [hcoeff, if_pos (by omega : 1 < n)]
    have hc := congrArg (fun Q : Polynomial F => Q.coeff 1) heq
    rw [hp1, hs1] at hc
    exact zero_ne_one hc

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.RealTorsion
section
open NumberField
noncomputable section
namespace Catalan.UnitQuotient
variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

lemma real_units_pow_injective (q : ℕ) (hq : Odd q) :
    Function.Injective (fun u : (𝓞 K)ˣ => u ^ q) := by
  intro a b hab
  let w0 : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  let φ : K →+* ℝ := NumberField.InfinitePlace.embedding_of_isReal
    (NumberField.IsTotallyReal.isReal w0)
  have hab' : (φ ((a : 𝓞 K) : K)) ^ q = (φ ((b : 𝓞 K) : K)) ^ q := by
    have h := congrArg (fun u : (𝓞 K)ˣ => φ ((u : 𝓞 K) : K)) hab
    change φ (((a : 𝓞 K) ^ q : 𝓞 K) : K) =
      φ (((b : 𝓞 K) ^ q : 𝓞 K) : K) at h
    simpa only [map_pow] using h
  have huv : φ ((a : 𝓞 K) : K) = φ ((b : 𝓞 K) : K) := hq.pow_injective hab'
  have huv' : ((a : 𝓞 K) : K) = ((b : 𝓞 K) : K) := φ.injective huv
  apply Units.ext
  exact NumberField.RingOfIntegers.coe_injective huv'

lemma real_torsion_le_qPowers (q : ℕ) (hq : Odd q) :
    NumberField.Units.torsion K ≤ qPowers (𝓞 K)ˣ q := by
  intro u hu
  have hinj : Function.Injective (fun a : NumberField.Units.torsion K => a ^ q) := by
    intro a b hab
    apply Subtype.ext
    exact real_units_pow_injective K q hq (congrArg Subtype.val hab)
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj ⟨u, hu⟩
  exact ⟨(v : (𝓞 K)ˣ), congrArg Subtype.val hv⟩

end Catalan.UnitQuotient
end
end


-- Catalan.CaseOne.RealUnits
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

lemma real_unitReductionMap_bijective (q : ℕ) (hq : Odd q) :
    Function.Bijective (unitReductionMap K q) :=
  unitReductionMap_bijective_of_torsion_le K q
    (UnitQuotient.real_torsion_le_qPowers K q hq)

lemma real_unitRepresentation_charpoly (q : ℕ) [Fact q.Prime] (hq : Odd q)
    (τ : G p K) :
    (unitRepresentation p K q τ).charpoly =
      (integralUnitRepresentation p K τ).charpoly.map (Int.castRingHom (ZMod q)) :=
  unitRepresentation_charpoly_of_torsion_le p K q
    (UnitQuotient.real_torsion_le_qPowers K q hq) τ

lemma real_unit_charpoly_of_generator [IsGalois ℚ K]
    (q : ℕ) [Fact q.Prime] (hq : Odd q) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    (unitRepresentation p K q τ).charpoly =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)),
        (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  rw [real_unitRepresentation_charpoly p K q hq τ,
    integralUnit_charpoly_of_generator p K τ hτ]
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

lemma real_unit_minpoly_of_generator [IsGalois ℚ K]
    (q : ℕ) [Fact q.Prime] (hq : Odd q) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ)
    (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    minpoly (ZMod q) (unitRepresentation p K q τ) =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)),
        (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  have hchar := real_unit_charpoly_of_generator p K q hq τ hτ
  have hsf : Squarefree (unitRepresentation p K q τ).charpoly := by
    rw [hchar]
    exact UnitReduction.geometricSum_squarefree q _ hqn
  rw [UnitReduction.minpoly_eq_charpoly_of_polynomial_cyclic _
    (UnitReduction.exists_cyclic_vector_of_squarefree_charpoly _ hsf), hchar]

end Catalan.UnitModule
end
end


-- Catalan.Density.FUnits
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime]

local instance (priority := 10000) instZModSelfModuleFUnits : Module (ZMod q) (ZMod q) :=
  Semiring.toModule
local instance (priority := 10000) instPrimePowerQuotientModuleFUnits
    (B : Type*) [CommGroup B] : Module (ZMod q) (UnitQuotient.PowerQuotient B q) :=
  AddCommGroup.zmodModule (UnitQuotient.powerQuotient_exponent (B := B) q)

lemma F_infinitePlace_card (hp2 : p ≠ 2) :
    Fintype.card (InfinitePlace (F p)) = (p - 1) / 2 := by
  have instRealF : IsTotallyReal (F p) := isTotallyReal_F p (Fact.out : p.Prime).pos
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
    finrank_F p Fact.out hp2]

lemma F_unit_charpoly (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (τ : G p (F p)) (hτ : ∀ σ : G p (F p), σ ∈ Subgroup.zpowers τ) :
    (UnitModule.unitRepresentation p (F p) q τ).charpoly =
      ∑ i ∈ Finset.range ((p - 1) / 2), (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  have instRealF : IsTotallyReal (F p) := isTotallyReal_F p (Fact.out : p.Prime).pos
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p (Fact.out : p.Prime).pos
  rw [UnitModule.real_unit_charpoly_of_generator p (F p) q
    ((Fact.out : q.Prime).odd_of_ne_two hq2) τ hτ, F_infinitePlace_card p hp2]

lemma F_unit_dual_charpoly (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (τ : G p (F p)) (hτ : ∀ σ : G p (F p), σ ∈ Subgroup.zpowers τ) :
    ((UnitModule.unitRepresentation p (F p) q).dual τ).charpoly =
      ∑ i ∈ Finset.range ((p - 1) / 2), (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  rw [UnitReduction.representation_dual_charpoly]
  apply F_unit_charpoly p q hp2 hq2 τ⁻¹
  simpa only [Subgroup.zpowers_inv] using hτ

lemma F_unit_dual_cyclic (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hdegree : ¬ q ∣ (p - 1) / 2) (τ : G p (F p))
    (hτ : ∀ σ : G p (F p), σ ∈ Subgroup.zpowers τ) :
    ∃ v : Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual τ),
      Function.Surjective (LinearMap.toSpanSingleton (Polynomial (ZMod q))
        (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual τ)) v) := by
  apply UnitReduction.exists_cyclic_vector_of_squarefree_charpoly
  rw [F_unit_dual_charpoly p q hp2 hq2 τ hτ]
  exact UnitReduction.geometricSum_squarefree q _ hdegree

lemma F_unit_dual_minpoly (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hdegree : ¬ q ∣ (p - 1) / 2) (τ : G p (F p))
    (hτ : ∀ σ : G p (F p), σ ∈ Subgroup.zpowers τ) :
    minpoly (ZMod q) ((UnitModule.unitRepresentation p (F p) q).dual τ) =
      ∑ i ∈ Finset.range ((p - 1) / 2), (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  rw [UnitReduction.minpoly_eq_charpoly_of_polynomial_cyclic _
    (F_unit_dual_cyclic p q hp2 hq2 hdegree τ hτ),
    F_unit_dual_charpoly p q hp2 hq2 τ hτ]

lemma F_unit_dual_projective_generator (hp7 : 7 ≤ p) (hq2 : q ≠ 2)
    (hdegree : ¬ q ∣ (p - 1) / 2) (τ : G p (F p))
    (hτ : ∀ σ : G p (F p), σ ∈ Subgroup.zpowers τ) :
    ∃ v : Module.Dual (ZMod q) (UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q),
      v ≠ 0 ∧ Function.Surjective
        (LinearMap.toSpanSingleton (Polynomial (ZMod q))
          (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual τ))
          (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual τ) v)) ∧
      ∀ (k : ℕ), k < (p - 1) / 2 → ∀ a : ZMod q,
        (((UnitModule.unitRepresentation p (F p) q).dual τ) ^ k) v = a • v →
          k = 0 ∧ a = 1 := by
  let T := (UnitModule.unitRepresentation p (F p) q).dual τ
  have hp2 : p ≠ 2 := by omega
  have hn : 2 < (p - 1) / 2 := by omega
  obtain ⟨w, hw⟩ := F_unit_dual_cyclic p q hp2 hq2 hdegree τ hτ
  let v := (Module.AEval'.of T).symm w
  have hv : Function.Surjective (LinearMap.toSpanSingleton (Polynomial (ZMod q))
      (Module.AEval' T) (Module.AEval'.of T v)) := by
    simpa only [v, LinearEquiv.apply_symm_apply] using hw
  have hr (k : ℕ) (hk : k < (p - 1) / 2) (a : ZMod q)
      (hscalar : (T ^ k) v = a • v) : k = 0 ∧ a = 1 :=
    UnitReduction.cyclic_geometric_projective_rigidity T _ hn
      (F_unit_dual_minpoly p q hp2 hq2 hdegree τ hτ) v hv k hk a hscalar
  refine ⟨v, ?_, hv, hr⟩
  intro hz
  have hbad := (hr 0 (by omega) 0 (by simp [hz])).2
  exact zero_ne_one hbad

end Catalan.A3
end
end


-- Catalan.Density.FUnitAugmentation
section
open NumberField
open scoped BigOperators
noncomputable section
namespace Catalan.A3

private lemma representation_sum_eq_sum_powers
    {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
    (pi : Representation k G V) (gamma : G) (hgamma : ∀ g : G, g ∈ Subgroup.zpowers gamma) :
    (∑ g : G, pi g) = ∑ i ∈ Finset.range (Nat.card G), (pi gamma) ^ i := by
  have h := congrArg pi.asAlgebraHom (UnitReduction.groupNorm_eq_sum_powers k G gamma hgamma)
  simpa only [UnitReduction.groupNorm, map_sum, map_pow,
    Representation.asAlgebraHom_single_one] using h

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
local instance unitAugmentationGalFintype : Fintype (G p (F p)) := Fintype.ofFinite _

lemma F_unit_finrank_add_one (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    Module.finrank (ZMod q) (UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q) + 1 =
      Fintype.card (G p (F p)) := by
  have instCyclicF : IsCyclic (G p (F p)) := gal_F_cyclic p Fact.out
  obtain ⟨gamma, hgamma⟩ := IsCyclic.exists_generator (α := G p (F p))
  let T := UnitModule.unitRepresentation p (F p) q gamma
  have hpoly : T.charpoly * (Polynomial.X - Polynomial.C (1 : ZMod q)) =
      Polynomial.X ^ ((p - 1) / 2) - Polynomial.C (1 : ZMod q) := by
    rw [show T.charpoly = _ from F_unit_charpoly p q hp2 hq2 gamma hgamma]
    simpa only [Polynomial.C_1] using geom_sum_mul (Polynomial.X : Polynomial (ZMod q)) ((p - 1) / 2)
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul T.charpoly_monic.ne_zero (Polynomial.X_sub_C_ne_zero 1),
    LinearMap.charpoly_natDegree, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_pow_sub_C] at hdeg
  rw [← Nat.card_eq_fintype_card, card_gal_F p Fact.out hp2]
  exact hdeg

lemma F_unit_norm_zero (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q) :
    ∑ g : G p (F p), UnitModule.unitRepresentation p (F p) q g z = 0 := by
  have instCyclicF : IsCyclic (G p (F p)) := gal_F_cyclic p Fact.out
  obtain ⟨gamma, hgamma⟩ := IsCyclic.exists_generator (α := G p (F p))
  let pi := UnitModule.unitRepresentation p (F p) q
  have hCH := LinearMap.aeval_self_charpoly (pi gamma)
  rw [F_unit_charpoly p q hp2 hq2 gamma hgamma] at hCH
  simp only [map_sum, map_pow, Polynomial.aeval_X] at hCH
  have hsum : (∑ g : G p (F p), pi g) = 0 := by
    rw [representation_sum_eq_sum_powers pi gamma hgamma, card_gal_F p Fact.out hp2]
    exact hCH
  have h := LinearMap.congr_fun hsum z
  simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using h

end Catalan.A3
end
end


-- Catalan.Density.OrbitCoordinates
section
open scoped BigOperators
noncomputable section
namespace Catalan.Residue

variable (k G : Type*) [Field k] [Group G] [Fintype G]

def sumZero : Submodule k (G → k) :=
  LinearMap.ker (∑ g : G, (LinearMap.proj g : (G → k) →ₗ[k] k))

variable {k G} {V : Type*} [AddCommGroup V] [Module k V]

def inverseOrbitMap (pi : Representation k G V) (f : V →ₗ[k] k) :
    V →ₗ[k] (G → k) := LinearMap.pi (fun g => f.comp (pi g⁻¹))

lemma mem_sumZero (z : G → k) : z ∈ sumZero k G ↔ ∑ g : G, z g = 0 := by
  simp only [sumZero, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

lemma inverseOrbitMap_apply (pi : Representation k G V) (f : V →ₗ[k] k)
    (z : V) (g : G) : inverseOrbitMap pi f z g = f (pi g⁻¹ z) := rfl

lemma inverseOrbitMap_equivariant (pi : Representation k G V) (f : V →ₗ[k] k)
    (sigma : G) (z : V) (g : G) :
    inverseOrbitMap pi f (pi sigma z) g = inverseOrbitMap pi f z (sigma⁻¹ * g) := by
  simp only [inverseOrbitMap_apply, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

lemma inverseOrbitMap_range_eq_sumZero [FiniteDimensional k V]
    (pi : Representation k G V) (f : V →ₗ[k] k)
    (hinj : Function.Injective (inverseOrbitMap pi f))
    (hnorm : ∀ z : V, ∑ g : G, pi g z = 0)
    (hdim : Module.finrank k V + 1 = Fintype.card G) :
    LinearMap.range (inverseOrbitMap pi f) = sumZero k G := by
  classical
  have hle : LinearMap.range (inverseOrbitMap pi f) ≤ sumZero k G := by
    rintro _ ⟨z, rfl⟩
    rw [mem_sumZero]
    simp only [inverseOrbitMap_apply]
    rw [← map_sum]
    have hinv : (∑ g : G, pi g⁻¹ z) = ∑ g : G, pi g z :=
      Equiv.sum_comp (Equiv.inv G) (fun g : G => pi g z)
    rw [hinv, hnorm, map_zero]
  let sumMap : (G → k) →ₗ[k] k := ∑ g : G, (LinearMap.proj g : (G → k) →ₗ[k] k)
  have hsurj : Function.Surjective sumMap := by
    intro a
    refine ⟨fun g : G => if g = 1 then a else 0, ?_⟩
    simp [sumMap, LinearMap.sum_apply, LinearMap.proj_apply]
  have hrank := sumMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, CommSemiring.finrank_self,
    Module.finrank_fintype_fun_eq_card] at hrank
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj hinj]
  change Module.finrank k V = Module.finrank k (LinearMap.ker sumMap)
  omega

end Catalan.Residue
end
end


-- Catalan.Density.ResidueCoordinate
section
noncomputable section
namespace Catalan.A3

local instance (priority := 10000) instZModSelfModuleResidueCoordinate (q : ℕ) [Fact q.Prime] :
    Module (ZMod q) (ZMod q) := Semiring.toModule
local instance (priority := 10000) instPrimePowerQuotientModuleResidueCoordinate
    (q : ℕ) [Fact q.Prime] (B : Type*) [CommGroup B] :
    Module (ZMod q) (UnitQuotient.PowerQuotient B q) :=
  AddCommGroup.zmodModule (UnitQuotient.powerQuotient_exponent (B := B) q)

lemma exists_residue_power_coordinate
    (q ell : ℕ) [Fact q.Prime] [Fact ell.Prime] (hdiv : q ∣ ell - 1) :
    ∃ g : (ZMod ell)ˣ, (∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers g) ∧
      ∃ e : UnitQuotient.PowerQuotient (ZMod ell)ˣ q ≃ₗ[ZMod q] ZMod q,
        e (UnitQuotient.powerClass q g) = 1 := by
  let G := (ZMod ell)ˣ
  let instCyclicG : IsCyclic G := by
    dsimp [G]
    exact ZMod.isCyclic_units_prime (Fact.out : ell.Prime)
  let g : G := IsCyclic.exists_generator (α := G) |>.choose
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
    IsCyclic.exists_generator (α := G) |>.choose_spec
  have hcardG : Nat.card G = ell - 1 := by
    dsimp [G]
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_units, ZMod.card]
  have hqgcd : Nat.gcd (ell - 1) q = q := by
    rw [Nat.gcd_eq_right_iff_dvd]
    exact hdiv
  have hqPowers : UnitQuotient.qPowers G q =
      (powMonoidHom q : G →* G).range := by
    ext x
    rfl
  have hcardQ : Nat.card (G ⧸ UnitQuotient.qPowers G q) = q := by
    rw [← Subgroup.index_eq_card, hqPowers,
      IsCyclic.index_powMonoidHom_range G q, hcardG, hqgcd]
  let gQ : G ⧸ UnitQuotient.qPowers G q :=
    QuotientGroup.mk' (UnitQuotient.qPowers G q) g
  have hgQ : ∀ x : G ⧸ UnitQuotient.qPowers G q,
      x ∈ Subgroup.zpowers gQ := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (UnitQuotient.qPowers G q) x
    obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff).mp (hg x)
    rw [← hk, map_zpow]
    exact Subgroup.zpow_mem_zpowers _ _
  have hgQadd : ∀ x : Additive (G ⧸ UnitQuotient.qPowers G q),
      x ∈ AddSubgroup.zmultiples (Additive.ofMul gQ) := by
    intro x
    obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff).mp (hgQ (Additive.toMul x))
    apply (AddSubgroup.mem_zmultiples_iff).mpr
    refine ⟨k, ?_⟩
    change Additive.ofMul (gQ ^ k) = x
    rw [hk]
    rfl
  let ea : ZMod q ≃+ Additive (G ⧸ UnitQuotient.qPowers G q) :=
    zmodAddEquivOfGenerator hgQadd hcardQ
  letI : Module (ZMod q) (ZMod q) := Semiring.toModule
  letI : Module (ZMod q) (UnitQuotient.PowerQuotient G q) :=
    UnitQuotient.powerQuotientModule G q
  let e : UnitQuotient.PowerQuotient G q ≃ₗ[ZMod q] ZMod q :=
    LinearEquiv.ofBijective (ea.symm.toAddMonoidHom.toZModLinearMap q)
      ea.symm.bijective
  dsimp only [G] at e
  refine ⟨g, hg, ⟨e, ?_⟩⟩
  change ea.symm (Additive.ofMul gQ) = 1
  rw [← zmodAddEquivOfGenerator_apply_one hgQadd hcardQ]
  exact ea.symm_apply_apply 1

end Catalan.A3
end
end


-- Catalan.Density.SupExt
section
noncomputable section
namespace Catalan.FieldTower

lemma sup_algHom_ext
    (F L E : Type*) [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (H M : IntermediateField F L) (φ ψ : ↥(H ⊔ M) →ₐ[F] E)
    (hH : ∀ x : H, φ (IntermediateField.inclusion (show H ≤ H ⊔ M from le_sup_left) x) =
      ψ (IntermediateField.inclusion (show H ≤ H ⊔ M from le_sup_left) x))
    (hM : ∀ x : M, φ (IntermediateField.inclusion (show M ≤ H ⊔ M from le_sup_right) x) =
      ψ (IntermediateField.inclusion (show M ≤ H ⊔ M from le_sup_right) x)) :
    φ = ψ := by
  have hsup : H ⊔ M = IntermediateField.adjoin F ((H : Set L) ∪ (M : Set L)) := by
    simp only [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
  apply IntermediateField.algHom_ext_of_eq_adjoin F hsup
  intro x hx
  rcases hx with hx | hx
  · exact hH ⟨x, hx⟩
  · exact hM ⟨x, hx⟩

end Catalan.FieldTower
end
end


-- Catalan.Density.HRelative
section
noncomputable section
namespace Catalan.A3

lemma isGalois_Hsub (p q : ℕ) : IsGalois (F p) (Hsub p q) := by
  let instNormalFamily : ∀ J : {J : IntermediateField (F p) Omega |
      UnramifiedAbelianQ p q J}, Normal (F p) J.val :=
    fun J => J.property.2.1.to_normal
  let instNormalH : Normal (F p) (Hsub p q) := by
    unfold Hsub
    rw [sSup_eq_iSup']
    infer_instance
  exact {}

private lemma fixes_Hsub_of_fixes_witnesses (p q : ℕ)
    (σ : Omega ≃ₐ[F p] Omega)
    (hσ : ∀ (J : IntermediateField (F p) Omega), UnramifiedAbelianQ p q J →
      ∀ x ∈ J, σ x = x) : ∀ x ∈ Hsub p q, σ x = x := by
  have hle : Hsub p q ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    apply sSup_le
    intro J hJ
    apply (IntermediateField.le_iff_le (Subgroup.zpowers σ) J).mpr
    apply Subgroup.zpowers_le.mpr
    exact (IntermediateField.mem_fixingSubgroup_iff J σ).mpr (hσ J hJ)
  exact (IntermediateField.mem_fixingSubgroup_iff (Hsub p q) σ).mp
    ((IntermediateField.le_iff_le (Subgroup.zpowers σ) (Hsub p q)).mp hle
      (Subgroup.mem_zpowers σ))

lemma Hsub_gal_pow_eq_one (p q : ℕ) (σ : Hsub p q ≃ₐ[F p] Hsub p q) :
    σ ^ q = 1 := by
  let instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  let instAlgebraicFOmega : Algebra.IsAlgebraic (F p) Omega :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (F p)
  let instAlgClosureFOmega : IsAlgClosure (F p) Omega := ⟨inferInstance, inferInstance⟩
  let instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  obtain ⟨s, hs⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := F p) (E := Omega) (K₁ := Hsub p q) σ
  have hfix : ∀ x ∈ Hsub p q, (s ^ q) x = x := by
    apply fixes_Hsub_of_fixes_witnesses p q
    intro J hJ
    let instGaloisJ : IsGalois (F p) J := hJ.2.1
    apply (AlgEquiv.restrictNormal_eq_one_iff J (s ^ q)).mp
    change (AlgEquiv.restrictNormalHom J) (s ^ q) = 1
    rw [map_pow]
    exact hJ.2.2.2.1 _
  have h := (AlgEquiv.restrictNormal_eq_one_iff (Hsub p q) (s ^ q)).mpr hfix
  change (AlgEquiv.restrictNormalHom (Hsub p q)) (s ^ q) = 1 at h
  rwa [map_pow, hs] at h

lemma Hsub_gal_mul_comm (p q : ℕ) (σ τ : Hsub p q ≃ₐ[F p] Hsub p q) :
    σ * τ = τ * σ := by
  let instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  let instAlgebraicFOmega : Algebra.IsAlgebraic (F p) Omega :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (F p)
  let instAlgClosureFOmega : IsAlgClosure (F p) Omega := ⟨inferInstance, inferInstance⟩
  let instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  obtain ⟨s, hs⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := F p) (E := Omega) (K₁ := Hsub p q) σ
  obtain ⟨t, ht⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := F p) (E := Omega) (K₁ := Hsub p q) τ
  have hfix : ∀ x ∈ Hsub p q, ((s * t) * (t * s)⁻¹) x = x := by
    apply fixes_Hsub_of_fixes_witnesses p q
    intro J hJ
    let instGaloisJ : IsGalois (F p) J := hJ.2.1
    apply (AlgEquiv.restrictNormal_eq_one_iff J _).mp
    change (AlgEquiv.restrictNormalHom J) ((s * t) * (t * s)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul]
    exact mul_inv_eq_one.mpr (hJ.2.2.1 _ _)
  have h := (AlgEquiv.restrictNormal_eq_one_iff (Hsub p q) _).mpr hfix
  change (AlgEquiv.restrictNormalHom (Hsub p q)) ((s * t) * (t * s)⁻¹) = 1 at h
  rw [map_mul, map_inv, map_mul, map_mul, hs, ht] at h
  exact mul_inv_eq_one.mp h

end Catalan.A3
end
end


-- Catalan.Density.AbsoluteB
section
noncomputable section
namespace Catalan.A3

lemma isGalois_Bsub_rat (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsGalois ℚ (Bsub p q) := by
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
    AlgebraicClosure.isAlgebraic ℚ
  have instNeZeroQ : NeZero q := ⟨hq.ne'⟩
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  have instNormalF : Normal ℚ (Fsub p) := by
    change Normal ℚ (F p)
    exact instAbelianF.toIsGalois.to_normal
  let C : IntermediateField ℚ Omega := IntermediateField.adjoin ℚ {primitiveRoot q}
  have instCyclotomicC : IsCyclotomicExtension {q} ℚ C :=
    (primitiveRoot_spec q hq).intermediateField_adjoin_isCyclotomicExtension ℚ
  have instGaloisC : IsGalois ℚ C := IsCyclotomicExtension.isGalois {q} ℚ C
  have hB : (Bsub p q).restrictScalars ℚ = Fsub p ⊔ C :=
    IntermediateField.restrictScalars_adjoin_eq_sup ℚ (Fsub p) {primitiveRoot q}
  have instNormalB : Normal ℚ (Bsub p q) := by
    change Normal ℚ ((Bsub p q).restrictScalars ℚ)
    rw [hB]
    exact @IntermediateField.normal_sup ℚ Omega _ _ _ (Fsub p) C instNormalF instGaloisC.to_normal
  exact isGalois_iff.mpr ⟨inferInstance, instNormalB⟩

end Catalan.A3
end
end


-- Catalan.Density.FiniteM
section
noncomputable section
namespace Catalan.A3

lemma finiteDimensional_Msub (p q : ℕ) (hq : 0 < q) :
    FiniteDimensional (F p) (Msub p q) := by
  classical
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
    AlgebraicClosure.isAlgebraic ℚ
  have instNeZeroQ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨S, hS, hSfin⟩ :=
    (Monoid.fg_iff (M := (NumberField.RingOfIntegers (F p))ˣ)).mp inferInstance
  let root : (NumberField.RingOfIntegers (F p))ˣ → Omega := fun u =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq
      (algebraMap (F p) Omega (((u : NumberField.RingOfIntegers (F p)) : F p))) hq)
  have hroot (u : (NumberField.RingOfIntegers (F p))ˣ) :
      root u ^ q = algebraMap (F p) Omega
        (((u : NumberField.RingOfIntegers (F p)) : F p)) :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ hq)
  let E : IntermediateField (F p) Omega :=
    Bsub p q ⊔ IntermediateField.adjoin (F p) (root '' S)
  have instFiniteRootSet : Finite (root '' S) := (hSfin.image root).to_subtype
  have instFiniteRootField :
      FiniteDimensional (F p) (IntermediateField.adjoin (F p) (root '' S)) := by
    apply IntermediateField.finiteDimensional_adjoin
    intro r _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) r).isIntegral.tower_top
  have instFiniteE : FiniteDimensional (F p) E :=
    IntermediateField.finiteDimensional_sup _ _
  have hB : Bsub p q ≤ E := le_sup_left
  have hRootField : IntermediateField.adjoin (F p) (root '' S) ≤ E := le_sup_right
  have hgen (u : (NumberField.RingOfIntegers (F p))ˣ) (hu : u ∈ S) : root u ∈ E :=
    hRootField (IntermediateField.subset_adjoin (F p) (root '' S) ⟨u, hu, rfl⟩)
  have hunit (u : (NumberField.RingOfIntegers (F p))ˣ) :
      ∃ t : Omega, t ∈ E ∧ t ^ q = algebraMap (F p) Omega
        (((u : NumberField.RingOfIntegers (F p)) : F p)) := by
    have hu : u ∈ Submonoid.closure S := by rw [hS]; trivial
    induction hu using Submonoid.closure_induction with
    | mem u hu => exact ⟨root u, hgen u hu, hroot u⟩
    | one => exact ⟨1, E.one_mem, by simp⟩
    | mul u v hu hv ihu ihv =>
      obtain ⟨s, hs, hsPow⟩ := ihu
      obtain ⟨t, ht, htPow⟩ := ihv
      refine ⟨s * t, E.mul_mem hs ht, ?_⟩
      rw [mul_pow, hsPow, htPow]
      simp
  have hzeta : primitiveRoot q ∈ E :=
    hB (IntermediateField.subset_adjoin (F p) _ (Set.mem_singleton _))
  have hrad : unitRadicals p q ⊆ E := by
    rintro r ⟨u, hrPow⟩
    change r ∈ E
    obtain ⟨t, ht, htPow⟩ := hunit u
    have ht0 : t ≠ 0 := by
      intro ht0
      have huF : ((u : NumberField.RingOfIntegers (F p)) : F p) = 0 := by
        apply (algebraMap (F p) Omega).injective
        rw [map_zero, ← htPow, ht0, zero_pow hq.ne']
      have huO : (u : NumberField.RingOfIntegers (F p)) = 0 := by
        apply Subtype.ext
        exact huF
      exact Units.ne_zero u huO
    have hratio : (r / t) ^ q = 1 := by
      rw [div_pow, hrPow, ← htPow, div_self (pow_ne_zero q ht0)]
    obtain ⟨i, hi, hratioPow⟩ := (primitiveRoot_spec q hq).eq_pow_of_pow_eq_one hratio
    have hratiomem : r / t ∈ E := hratioPow ▸ pow_mem hzeta i
    simpa only [div_mul_cancel₀ r ht0] using E.mul_mem hratiomem ht
  have hME : Msub p q ≤ E :=
    sup_le hB (IntermediateField.adjoin_le_iff.mpr hrad)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hME).toLinearMap
    (IntermediateField.inclusion_injective hME)

lemma numberField_Msub (p q : ℕ) (hq : 0 < q) : NumberField (Msub p q) := by
  have instFiniteM : FiniteDimensional (F p) (Msub p q) := finiteDimensional_Msub p q hq
  exact NumberField.of_module_finite (F p) (Msub p q)

end Catalan.A3
end
end


-- Catalan.Density.AbsoluteM
section
noncomputable section
namespace Catalan.A3

lemma isGalois_Msub_rat (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsGalois ℚ (Msub p q) := by
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
    AlgebraicClosure.isAlgebraic ℚ
  have instAlgClosureOmega : IsAlgClosure ℚ Omega := ⟨inferInstance, inferInstance⟩
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  have instFiniteM : FiniteDimensional (F p) (Msub p q) := finiteDimensional_Msub p q hq
  have instFiniteRatM : FiniteDimensional ℚ (Msub p q) :=
    FiniteDimensional.trans ℚ (F p) (Msub p q)
  have instNeZeroQ : NeZero q := ⟨hq.ne'⟩
  let A : IntermediateField ℚ Omega := (Msub p q).restrictScalars ℚ
  let S : Set Omega := {primitiveRoot q} ∪ unitRadicals p q
  have hA : A = Fsub p ⊔ IntermediateField.adjoin ℚ S := by
    dsimp only [A, Msub, Bsub, S]
    rw [← IntermediateField.adjoin_union]
    exact IntermediateField.restrictScalars_adjoin_eq_sup ℚ (Fsub p) _
  have hFA : Fsub p ≤ A := by rw [hA]; exact le_sup_left
  have hgen (z : Omega) (hz : z ∈ S) : z ∈ A := by
    rw [hA]
    exact (show IntermediateField.adjoin ℚ S ≤ Fsub p ⊔ IntermediateField.adjoin ℚ S
      from le_sup_right) (IntermediateField.subset_adjoin ℚ S hz)
  have hzeta : primitiveRoot q ∈ A := hgen _ (Or.inl rfl)
  have instNormalRatM : Normal ℚ (Msub p q) := by
    change Normal ℚ A
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro σ
    have hFmap : (Fsub p).map σ.toAlgHom ≤ Fsub p :=
      (IntermediateField.normal_iff_forall_map_le').mp
        (inferInstance : Normal ℚ (Fsub p)) σ
    have hSmap : σ '' S ⊆ A := by
      rintro _ ⟨r, hr, rfl⟩
      rcases hr with hr | hr
      · obtain rfl := Set.mem_singleton_iff.mp hr
        have hpow : σ (primitiveRoot q) ^ q = 1 := by
          rw [← map_pow, (primitiveRoot_spec q hq).pow_eq_one, map_one]
        obtain ⟨i, _, hi⟩ := (primitiveRoot_spec q hq).eq_pow_of_pow_eq_one hpow
        rw [← hi]
        exact pow_mem hzeta i
      · obtain ⟨u, hu⟩ := hr
        let τ : F p ≃ₐ[ℚ] F p := σ.restrictNormal (F p)
        let u' : (NumberField.RingOfIntegers (F p))ˣ :=
          Units.mapEquiv (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv) u
        apply hgen
        right
        refine ⟨u', ?_⟩
        rw [← map_pow, hu]
        change σ (algebraMap (F p) Omega (((u : NumberField.RingOfIntegers (F p)) : F p))) =
          algebraMap (F p) Omega (τ (((u : NumberField.RingOfIntegers (F p)) : F p)))
        exact (AlgEquiv.restrictNormal_commutes σ (F p) _).symm
    calc
      A.map σ.toAlgHom = (Fsub p).map σ.toAlgHom ⊔ IntermediateField.adjoin ℚ (σ '' S) := by
        rw [hA, IntermediateField.map_sup, IntermediateField.adjoin_map]
        rfl
      _ ≤ A := sup_le (hFmap.trans hFA) (IntermediateField.adjoin_le_iff.mpr hSmap)
  exact isGalois_iff.mpr ⟨inferInstance, instNormalRatM⟩

end Catalan.A3
end
end


-- Catalan.Density.ConjugateOver
section
noncomputable section
namespace Catalan.Kummer
variable (k B L : Type*) [Field k] [Field B] [Field L]
variable [Algebra k B] [Algebra k L] [Algebra B L] [IsScalarTower k B L] [Normal k B]

def conjugateOver (σ : L ≃ₐ[k] L) (τ : L ≃ₐ[B] L) : L ≃ₐ[B] L where
  toRingEquiv := (σ * τ.restrictScalars k * σ⁻¹).toRingEquiv
  commutes' b := by
    change σ (τ (σ⁻¹ (algebraMap B L b))) = algebraMap B L b
    rw [← (σ⁻¹).restrictNormal_commutes B b, τ.commutes,
      (σ⁻¹).restrictNormal_commutes B b]
    exact σ.apply_symm_apply _

lemma conjugateOver_apply (σ : L ≃ₐ[k] L) (τ : L ≃ₐ[B] L) (x : L) :
    conjugateOver k B L σ τ x = σ (τ (σ⁻¹ x)) := rfl

lemma conjugateOver_restrictScalars (σ : L ≃ₐ[k] L) (τ : L ≃ₐ[B] L) :
    (conjugateOver k B L σ τ).restrictScalars k = σ * τ.restrictScalars k * σ⁻¹ := by
  ext x
  rfl

lemma conjugateOver_eq_self_of_commute (σ : L ≃ₐ[k] L) (τ : L ≃ₐ[B] L)
    (h : σ * τ.restrictScalars k = τ.restrictScalars k * σ) :
    conjugateOver k B L σ τ = τ := by
  have heq : (conjugateOver k B L σ τ).restrictScalars k = τ.restrictScalars k := by
    rw [conjugateOver_restrictScalars, h, mul_assoc, mul_inv_cancel, mul_one]
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun heq x

end Catalan.Kummer
end
end


-- Catalan.Density.UnitRoots
section
noncomputable section
namespace Catalan.A3

def kummerZeta (p q : ℕ) : Bsub p q :=
  ⟨primitiveRoot q, IntermediateField.subset_adjoin (F p) _ (by simp)⟩

lemma kummerZeta_spec (p q : ℕ) (hq : 0 < q) : IsPrimitiveRoot (kummerZeta p q) q := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
  exact primitiveRoot_spec q hq

def kummerZetaM (p q : ℕ) : Msub p q :=
  ⟨primitiveRoot q, (show Bsub p q ≤ Msub p q from le_sup_left)
    (IntermediateField.subset_adjoin (F p) _ (by simp))⟩

lemma kummerZetaM_spec (p q : ℕ) (hq : 0 < q) :
    IsPrimitiveRoot (kummerZetaM p q) q := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
  exact primitiveRoot_spec q hq

lemma exists_unitRoot_M (p q : ℕ) (hq : 0 < q) (u : (NumberField.RingOfIntegers (F p))ˣ) :
    ∃ r : Msub p q, r ^ q = algebraMap (F p) (Msub p q)
      (((u : NumberField.RingOfIntegers (F p)) : F p)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (F p) Omega (((u : NumberField.RingOfIntegers (F p)) : F p))) hq
  have hrmem : r ∈ Msub p q :=
    (show IntermediateField.adjoin (F p) (unitRadicals p q) ≤ Msub p q from le_sup_right)
      (IntermediateField.subset_adjoin (F p) _ ⟨u, hr⟩)
  refine ⟨⟨r, hrmem⟩, ?_⟩
  exact Subtype.ext hr

def unitRoot (p q : ℕ) (hq : 0 < q) (u : (NumberField.RingOfIntegers (F p))ˣ) : Msub p q :=
  Classical.choose (exists_unitRoot_M p q hq u)

lemma unitRoot_pow (p q : ℕ) (hq : 0 < q) (u : (NumberField.RingOfIntegers (F p))ˣ) :
    unitRoot p q hq u ^ q = algebraMap (F p) (Msub p q)
      (((u : NumberField.RingOfIntegers (F p)) : F p)) :=
  Classical.choose_spec (exists_unitRoot_M p q hq u)

lemma unitRoot_ne_zero (p q : ℕ) (hq : 0 < q) (u : (NumberField.RingOfIntegers (F p))ˣ) :
    unitRoot p q hq u ≠ 0 := by
  intro hz
  have h := unitRoot_pow p q hq u
  rw [hz, zero_pow hq.ne'] at h
  have hF : ((u : NumberField.RingOfIntegers (F p)) : F p) = 0 :=
    (algebraMap (F p) (Msub p q)).injective (h.symm.trans (map_zero _).symm)
  exact NumberField.Units.coe_ne_zero u hF

end Catalan.A3
end
end


-- Catalan.Density.KummerTower
section
noncomputable section
namespace Catalan.A3

private theorem inclusion_algebraMap_coe {k L : Type*} [Field k] [Field L] [Algebra k L]
    {E D : IntermediateField k L} (h : E ≤ D) (b : E) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ((algebraMap E D b : D) : L) = (b : L) := rfl

instance instAlgebraBsubMsub (p q : ℕ) : Algebra (Bsub p q) (Msub p q) :=
  (IntermediateField.inclusion (show Bsub p q ≤ Msub p q from le_sup_left)).toRingHom.toAlgebra

instance instModuleBsubMsub (p q : ℕ) : Module (Bsub p q) (Msub p q) :=
  (instAlgebraBsubMsub p q).toModule

instance instScalarTowerFBsubMsub (p q : ℕ) :
    IsScalarTower (F p) (Bsub p q) (Msub p q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instScalarTowerBsubMsubOmega (p q : ℕ) :
    IsScalarTower (Bsub p q) (Msub p q) Omega :=
  IsScalarTower.of_algebraMap_eq' rfl

lemma algebraMap_Bsub_Msub_coe (p q : ℕ) (b : Bsub p q) :
    ((algebraMap (Bsub p q) (Msub p q) b : Msub p q) : Omega) = (b : Omega) := by
  exact inclusion_algebraMap_coe (show Bsub p q ≤ Msub p q from le_sup_left) b

lemma finiteDimensional_Msub_over_B (p q : ℕ) (hq : 0 < q) :
    FiniteDimensional (Bsub p q) (Msub p q) := by
  have instFiniteM : FiniteDimensional (F p) (Msub p q) := finiteDimensional_Msub p q hq
  exact FiniteDimensional.right (F p) (Bsub p q) (Msub p q)

lemma isGalois_Msub_over_B (p q : ℕ) (hq : 0 < q) :
    IsGalois (Bsub p q) (Msub p q) := by
  have instGaloisM : IsGalois (F p) (Msub p q) := isGalois_Msub p q hq
  exact IsGalois.tower_top_of_isGalois (F p) (Bsub p q) (Msub p q)

end Catalan.A3
end
end


-- Catalan.Density.RootCoordinates
section
noncomputable section
namespace Catalan.Kummer
variable (L : Type*) [Field L] (n : ℕ) [NeZero n]
variable (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n)

def rootsToPowers : rootsOfUnity n L ≃* Subgroup.zpowers ζ where
  toFun u := ⟨u.val, by rw [hζ.zpowers_eq]; exact u.property⟩
  invFun u := ⟨u.val, by rw [← hζ.zpowers_eq]; exact u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def rootsOfUnityCoordinate : Additive (rootsOfUnity n L) ≃+ ZMod n :=
  (rootsToPowers L n ζ hζ).toAdditive.trans hζ.zmodEquivZPowers.symm

lemma rootsOfUnityCoordinate_symm_nat (i : ℕ) :
    ((Additive.toMul ((rootsOfUnityCoordinate L n ζ hζ).symm (i : ZMod n)) :
      rootsOfUnity n L) : Lˣ) = ζ ^ i := by
  change ((Additive.toMul (hζ.zmodEquivZPowers (i : ZMod n)) : Subgroup.zpowers ζ) : Lˣ) = ζ ^ i
  rw [hζ.zmodEquivZPowers_apply_coe_nat]
  rfl

end Catalan.Kummer
end
end


-- Catalan.Density.RootRatio
section
noncomputable section
namespace Catalan.Kummer
variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (n : ℕ) [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
include hζ

lemma aut_fixed_of_pow_eq_one (σ : L ≃ₐ[K] L) (a : L) (ha : a ^ n = 1) :
    σ a = a := by
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) n :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, hi, hia⟩ := hζL.eq_pow_of_pow_eq_one ha
  rw [← hia, map_pow, σ.commutes, hia]

lemma root_ratio_independent (σ : L ≃ₐ[K] L) (r s : L)
    (hr : r ≠ 0) (hs : s ≠ 0) (hpow : r ^ n = s ^ n) :
    σ r / r = σ s / s := by
  have hquot : (r / s) ^ n = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero n hs)]
  have hfix : σ (r / s) = r / s :=
    aut_fixed_of_pow_eq_one K L n ζ hζ σ (r / s) hquot
  have hdiv : σ r / σ s = r / s := by
    rw [← map_div₀, hfix]
  apply (div_eq_div_iff hr hs).2
  have hcross : σ r * s = r * σ s :=
    (div_eq_div_iff ((map_ne_zero σ).2 hs) hs).mp hdiv
  simpa [mul_comm] using hcross

lemma root_ratio_aut_mul (σ τ : L ≃ₐ[K] L) (r : L) (hr : r ≠ 0)
    (a : K) (hpow : r ^ n = algebraMap K L a) :
    (σ * τ) r / r = (σ r / r) * (τ r / r) := by
  have hA : algebraMap K L a ≠ 0 := by
    rw [← hpow]
    exact pow_ne_zero n hr
  have hτpow : (τ r) ^ n = algebraMap K L a := by
    rw [← map_pow, hpow, τ.commutes]
  have hquot : (τ r / r) ^ n = 1 := by
    rw [div_pow, hτpow, hpow, div_self hA]
  have hfix : σ (τ r / r) = τ r / r :=
    aut_fixed_of_pow_eq_one K L n ζ hζ σ (τ r / r) hquot
  calc
    (σ * τ) r / r = σ (τ r) / r := by rw [AlgEquiv.mul_apply]
    _ = (σ (τ r) / σ r) * (σ r / r) := by
      field_simp [(map_ne_zero σ).2 hr, hr]
    _ = σ (τ r / r) * (σ r / r) := by rw [map_div₀]
    _ = (τ r / r) * (σ r / r) := by rw [hfix]
    _ = (σ r / r) * (τ r / r) := by ring

end Catalan.Kummer
end
end


-- Catalan.Density.PairingValues
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]

private lemma unitRoot_pow_B (u : (𝓞 (F p))ˣ) :
    unitRoot p q (Fact.out : q.Prime).pos u ^ q =
      algebraMap (Bsub p q) (Msub p q) (algebraMap (F p) (Bsub p q) ((u : 𝓞 (F p)) : F p)) := by
  rw [← IsScalarTower.algebraMap_apply, unitRoot_pow]

def kummerValue (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    rootsOfUnity q (Msub p q) :=
  rootsOfUnity.mkOfPowEq
    (σ (unitRoot p q (Fact.out : q.Prime).pos u) /
      unitRoot p q (Fact.out : q.Prime).pos u) (by
    rw [div_pow, ← map_pow, unitRoot_pow_B, σ.commutes]
    exact div_self (by
      rw [← unitRoot_pow_B]
      exact pow_ne_zero q (unitRoot_ne_zero p q (Fact.out : q.Prime).pos u)))

lemma kummerValue_val (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    (((kummerValue p q σ u : rootsOfUnity q (Msub p q)) : (Msub p q)ˣ) : Msub p q) =
      σ (unitRoot p q (Fact.out : q.Prime).pos u) /
        unitRoot p q (Fact.out : q.Prime).pos u := rfl

lemma kummerValue_eq_one_iff (σ : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (u : (𝓞 (F p))ˣ) : kummerValue p q σ u = 1 ↔
      σ (unitRoot p q (Fact.out : q.Prime).pos u) =
        unitRoot p q (Fact.out : q.Prime).pos u := by
  rw [Subtype.ext_iff, Units.ext_iff]
  change σ (unitRoot p q (Fact.out : q.Prime).pos u) /
    unitRoot p q (Fact.out : q.Prime).pos u = 1 ↔ _
  exact div_eq_one_iff_eq (unitRoot_ne_zero p q (Fact.out : q.Prime).pos u)

lemma kummerValue_mul_left (σ τ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    kummerValue p q (σ * τ) u = kummerValue p q σ u * kummerValue p q τ u := by
  apply Subtype.ext
  apply Units.ext
  change (σ * τ) (unitRoot p q (Fact.out : q.Prime).pos u) /
      unitRoot p q (Fact.out : q.Prime).pos u = _
  exact Kummer.root_ratio_aut_mul (Bsub p q) (Msub p q) q (kummerZeta p q)
    (kummerZeta_spec p q (Fact.out : q.Prime).pos) σ τ _
    (unitRoot_ne_zero p q (Fact.out : q.Prime).pos u) _ (unitRoot_pow_B p q u)

lemma kummerValue_mul_right (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u v : (𝓞 (F p))ˣ) :
    kummerValue p q σ (u * v) = kummerValue p q σ u * kummerValue p q σ v := by
  let hq := (Fact.out : q.Prime).pos
  have hpow : unitRoot p q hq (u * v) ^ q =
      (unitRoot p q hq u * unitRoot p q hq v) ^ q := by
    rw [mul_pow, unitRoot_pow, unitRoot_pow, unitRoot_pow]
    simp
  have hr := Kummer.root_ratio_independent (Bsub p q) (Msub p q) q (kummerZeta p q)
    (kummerZeta_spec p q hq) σ _ _ (unitRoot_ne_zero p q hq (u * v))
    (mul_ne_zero (unitRoot_ne_zero p q hq u) (unitRoot_ne_zero p q hq v)) hpow
  apply Subtype.ext
  apply Units.ext
  change σ (unitRoot p q hq (u * v)) / unitRoot p q hq (u * v) =
    (σ (unitRoot p q hq u) / unitRoot p q hq u) *
      (σ (unitRoot p q hq v) / unitRoot p q hq v)
  rw [hr, map_mul]
  exact mul_div_mul_comm _ _ _ _

lemma kummerValue_one_right (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    kummerValue p q σ 1 = 1 := by
  apply mul_left_cancel (a := kummerValue p q σ 1)
  rw [← kummerValue_mul_right, one_mul, mul_one]

lemma kummerValue_one_left (u : (𝓞 (F p))ˣ) : kummerValue p q 1 u = 1 := by
  apply Subtype.ext
  apply Units.ext
  change unitRoot p q (Fact.out : q.Prime).pos u /
    unitRoot p q (Fact.out : q.Prime).pos u = 1
  exact div_self (unitRoot_ne_zero p q (Fact.out : q.Prime).pos u)

def kummerPairingHom : (Msub p q ≃ₐ[Bsub p q] Msub p q) →*
    ((𝓞 (F p))ˣ →* rootsOfUnity q (Msub p q)) where
  toFun σ :=
    { toFun := kummerValue p q σ
      map_one' := kummerValue_one_right p q σ
      map_mul' := kummerValue_mul_right p q σ }
  map_one' := by
    apply MonoidHom.ext
    intro u
    exact kummerValue_one_left p q u
  map_mul' σ τ := by
    apply MonoidHom.ext
    intro u
    exact kummerValue_mul_left p q σ τ u

end Catalan.A3
end
end


-- Catalan.Density.UnitRootExt
section
noncomputable section
namespace Catalan.A3

lemma unitRoots_algHom_ext (p q : ℕ) (hq : 0 < q)
    (L : Type*) [Field L] [Algebra (F p) L]
    (φ ψ : Msub p q →ₐ[F p] L)
    (hζ : φ (kummerZetaM p q) = ψ (kummerZetaM p q))
    (hroots : ∀ u : (NumberField.RingOfIntegers (F p))ˣ,
      φ (unitRoot p q hq u) = ψ (unitRoot p q hq u)) :
    φ = ψ := by
  have instNeZeroQ : NeZero q := ⟨hq.ne'⟩
  have hM : Msub p q = IntermediateField.adjoin (F p)
      ({primitiveRoot q} ∪ unitRadicals p q) := by
    rw [Msub, Bsub, IntermediateField.adjoin_union]
  apply IntermediateField.algHom_ext_of_eq_adjoin (F p) hM
  intro r hr
  rcases hr with hr | hr
  · obtain rfl := Set.mem_singleton_iff.mp hr
    exact hζ
  · obtain ⟨u, hu⟩ := hr
    have hrmem : r ∈ Msub p q :=
      (show IntermediateField.adjoin (F p) (unitRadicals p q) ≤ Msub p q from le_sup_right)
        (IntermediateField.subset_adjoin (F p) _ ⟨u, hu⟩)
    let rM : Msub p q := ⟨r, hrmem⟩
    change φ rM = ψ rM
    have hrPow : rM ^ q = algebraMap (F p) (Msub p q)
        (((u : NumberField.RingOfIntegers (F p)) : F p)) := Subtype.ext hu
    have hratio : (rM / unitRoot p q hq u) ^ q = 1 := by
      rw [div_pow, hrPow, ← unitRoot_pow p q hq u,
        div_self (pow_ne_zero q (unitRoot_ne_zero p q hq u))]
    obtain ⟨i, _, hi⟩ := (kummerZetaM_spec p q hq).eq_pow_of_pow_eq_one hratio
    have hrEq : rM = kummerZetaM p q ^ i * unitRoot p q hq u := by
      rw [hi, div_mul_cancel₀ _ (unitRoot_ne_zero p q hq u)]
    simp only [hrEq, map_mul, map_pow, hζ, hroots u]

end Catalan.A3
end
end


-- Catalan.Density.Faithful
section
noncomputable section
namespace Catalan.A3

lemma kummerPairingHom_injective (p q : ℕ) [Fact q.Prime] :
    Function.Injective (kummerPairingHom p q) := by
  apply (injective_iff_map_eq_one (kummerPairingHom p q)).mpr
  intro σ hσ
  have hζmap : algebraMap (Bsub p q) (Msub p q) (kummerZeta p q) =
      kummerZetaM p q := by
    apply Subtype.ext
    exact algebraMap_Bsub_Msub_coe p q (kummerZeta p q)
  have hζ : σ (kummerZetaM p q) = kummerZetaM p q := by
    rw [← hζmap, σ.commutes]
  have hroots : ∀ u : (NumberField.RingOfIntegers (F p))ˣ,
      σ (unitRoot p q (Fact.out : q.Prime).pos u) =
        unitRoot p q (Fact.out : q.Prime).pos u := by
    intro u
    apply (kummerValue_eq_one_iff p q σ u).mp
    exact DFunLike.congr_fun hσ u
  have heq := unitRoots_algHom_ext p q (Fact.out : q.Prime).pos (Msub p q)
    (σ.toAlgHom.restrictScalars (F p)) (AlgHom.id (F p) (Msub p q)) hζ hroots
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun heq x

end Catalan.A3
end
end


-- Catalan.Density.PairingDual
section
open NumberField
noncomputable section
namespace Catalan.A3
open UnitQuotient
variable (p q : ℕ) [Fact q.Prime]

local instance (priority := 10000) instZModSelfModulePairingDual : Module (ZMod q) (ZMod q) :=
  Semiring.toModule
local instance (priority := 10000) instPrimePowerQuotientModulePairingDual
    (B : Type*) [CommGroup B] : Module (ZMod q) (PowerQuotient B q) :=
  AddCommGroup.zmodModule (UnitQuotient.powerQuotient_exponent (B := B) q)

def kummerZetaUnitM : (Msub p q)ˣ :=
  Units.mk0 (kummerZetaM p q)
    ((kummerZetaM_spec p q (Fact.out : q.Prime).pos).ne_zero (Fact.out : q.Prime).ne_zero)

lemma kummerZetaUnitM_spec : IsPrimitiveRoot (kummerZetaUnitM p q) q :=
  IsPrimitiveRoot.coe_units_iff.mp (kummerZetaM_spec p q (Fact.out : q.Prime).pos)

def kummerCoordinate : Additive (rootsOfUnity q (Msub p q)) ≃+ ZMod q :=
  Kummer.rootsOfUnityCoordinate (Msub p q) q (kummerZetaUnitM p q) (kummerZetaUnitM_spec p q)

def kummerQuotientValue (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    ((𝓞 (F p))ˣ ⧸ qPowers (𝓞 (F p))ˣ q) →* rootsOfUnity q (Msub p q) :=
  QuotientGroup.lift _ (kummerPairingHom p q σ) (by
    intro u hu
    change ∃ v : (𝓞 (F p))ˣ, v ^ q = u at hu
    obtain ⟨v, rfl⟩ := hu
    change (kummerPairingHom p q σ) (v ^ q) = 1
    rw [map_pow]
    apply Subtype.ext
    exact (kummerValue p q σ v).property)

def kummerFunctional (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q) :=
  letI : Module (ZMod q) (ZMod q) := Semiring.toModule
  letI : Module (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q) :=
    UnitQuotient.powerQuotientModule (𝓞 (F p))ˣ q
  ((kummerCoordinate p q).toAddMonoidHom.comp
    (kummerQuotientValue p q σ).toAdditive).toZModLinearMap q

lemma kummerFunctional_apply (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    kummerFunctional p q σ (powerClass q u) =
      kummerCoordinate p q (Additive.ofMul (kummerValue p q σ u)) := by
  simp [kummerFunctional, kummerQuotientValue, powerClass, kummerPairingHom]

lemma kummerFunctional_apply_eq_zero_iff
    (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    kummerFunctional p q σ (powerClass q u) = 0 ↔ kummerValue p q σ u = 1 := by
  rw [kummerFunctional_apply]
  change kummerCoordinate p q (Additive.ofMul (kummerValue p q σ u)) = 0 ↔
    Additive.ofMul (kummerValue p q σ u) = 0
  constructor
  · intro h
    apply (kummerCoordinate p q).injective
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

lemma kummerFunctional_one : kummerFunctional p q 1 = 0 := by
  apply LinearMap.ext
  intro z
  induction z using QuotientGroup.induction_on with
  | _ u =>
    change kummerFunctional p q 1
      (Additive.ofMul (QuotientGroup.mk u)) = 0
    have h := kummerFunctional_apply p q 1 u
    change kummerFunctional p q 1 (Additive.ofMul (QuotientGroup.mk u)) = _ at h
    rw [h, kummerValue_one_left]
    simp

lemma kummerFunctional_mul (σ τ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    kummerFunctional p q (σ * τ) = kummerFunctional p q σ + kummerFunctional p q τ := by
  apply LinearMap.ext
  intro z
  induction z using QuotientGroup.induction_on with
  | _ u =>
    change kummerFunctional p q (σ * τ)
        (Additive.ofMul (QuotientGroup.mk u)) =
      kummerFunctional p q σ (Additive.ofMul (QuotientGroup.mk u)) +
        kummerFunctional p q τ (Additive.ofMul (QuotientGroup.mk u))
    have hστ := kummerFunctional_apply p q (σ * τ) u
    have hσ := kummerFunctional_apply p q σ u
    have hτ := kummerFunctional_apply p q τ u
    change kummerFunctional p q (σ * τ) (Additive.ofMul (QuotientGroup.mk u)) = _ at hστ
    change kummerFunctional p q σ (Additive.ofMul (QuotientGroup.mk u)) = _ at hσ
    change kummerFunctional p q τ (Additive.ofMul (QuotientGroup.mk u)) = _ at hτ
    rw [hστ, hσ, hτ, kummerValue_mul_left]
    exact (kummerCoordinate p q).map_add _ _

def kummerDualHom : (Msub p q ≃ₐ[Bsub p q] Msub p q) →*
    Multiplicative (Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q)) where
  toFun σ := Multiplicative.ofAdd (kummerFunctional p q σ)
  map_one' := kummerFunctional_one p q
  map_mul' := kummerFunctional_mul p q

end Catalan.A3
end
end


-- Catalan.Density.DualLeft
section
noncomputable section
namespace Catalan.A3

lemma kummerDualHom_injective (p q : ℕ) [Fact q.Prime] :
    Function.Injective (kummerDualHom p q) := by
  apply (injective_iff_map_eq_one (kummerDualHom p q)).mpr
  intro σ hσ
  have hzero : kummerFunctional p q σ = 0 := hσ
  apply kummerPairingHom_injective p q
  rw [map_one]
  apply MonoidHom.ext
  intro u
  change kummerValue p q σ u = 1
  apply (kummerFunctional_apply_eq_zero_iff p q σ u).mp
  exact DFunLike.congr_fun hzero (UnitQuotient.powerClass q u)

end Catalan.A3
end
end


-- Catalan.CaseOne.NormDescent
section
open NumberField
noncomputable section
namespace Catalan.UnitQuotient

lemma field_qth_root_of_coprime_degree
    (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (q : ℕ) (hc : Nat.Coprime q (Module.finrank F L)) (a : F)
    (h : ∃ b : L, b ^ q = algebraMap F L a) :
    ∃ b : F, b ^ q = a := by
  obtain ⟨b, hb⟩ := h
  have hnorm := congrArg (Algebra.norm F) hb
  rw [map_pow, Algebra.norm_algebraMap] at hnorm
  obtain ⟨c, _, hca⟩ := (pow_eq_pow_iff_of_coprime hc).mp hnorm
  exact ⟨c, hca.symm⟩

lemma unit_qth_root_of_field_qth_root
    (F : Type*) [Field F] [NumberField F] (q : ℕ) (hq : 0 < q)
    (u : (𝓞 F)ˣ) (h : ∃ b : F, b ^ q = ((u : 𝓞 F) : F)) :
    ∃ v : (𝓞 F)ˣ, v ^ q = u := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨B, hB⟩ := A1e.integral_qth_root q hq (u : 𝓞 F) b hb
  have hBpow : IsUnit (B ^ q) := by rw [hB]; exact u.isUnit
  have hBunit : IsUnit B := (isUnit_pow_iff hq.ne').mp hBpow
  refine ⟨hBunit.unit, ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hBunit.unit_spec, hB]

end Catalan.UnitQuotient
end
end


-- Catalan.Density.Bdegree
section
noncomputable section
namespace Catalan.A3

lemma finrank_B_lt (p q : ℕ) (hq : q.Prime) :
    Module.finrank (F p) (Bsub p q) < q := by
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
    AlgebraicClosure.isAlgebraic ℚ
  have hzint : IsIntegral (F p) (primitiveRoot q) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (primitiveRoot q)).isIntegral.tower_top
  have hroot : Polynomial.aeval (primitiveRoot q) (Polynomial.cyclotomic q (F p)) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact (primitiveRoot_spec q hq.pos).isRoot_cyclotomic hq.pos
  have hdiv := minpoly.dvd (F p) (primitiveRoot q) hroot
  have hle := Polynomial.natDegree_le_of_dvd hdiv (Polynomial.cyclotomic_ne_zero q (F p))
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq] at hle
  change Module.finrank (F p) (IntermediateField.adjoin (F p) {primitiveRoot q}) < q
  rw [IntermediateField.adjoin.finrank hzint]
  exact hle.trans_lt (Nat.sub_lt hq.pos (by decide))

lemma coprime_q_finrank_B (p q : ℕ) (hq : q.Prime) :
    Nat.Coprime q (Module.finrank (F p) (Bsub p q)) := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have hpos : 0 < Module.finrank (F p) (Bsub p q) := Module.finrank_pos
  exact (Nat.not_le_of_lt (finrank_B_lt p q hq)) (Nat.le_of_dvd hpos hd)

end Catalan.A3
end
end


-- Catalan.Density.UnitFieldInjection
section
open NumberField
noncomputable section
namespace Catalan.UnitQuotient
variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L]

def unitFieldMap : (𝓞 F)ˣ →* Lˣ :=
  Units.map (((algebraMap F L).comp (algebraMap (𝓞 F) F)).toMonoidHom)

def unitFieldPowerMap (q : ℕ) : PowerQuotient (𝓞 F)ˣ q →ₗ[ZMod q]
    PowerQuotient Lˣ q := powerMap q (unitFieldMap F L)

lemma unitFieldPowerMap_injective [FiniteDimensional F L]
    (q : ℕ) (hq : 0 < q) (hc : Nat.Coprime q (Module.finrank F L)) :
    Function.Injective (unitFieldPowerMap F L q) := by
  apply (injective_iff_map_eq_zero (unitFieldPowerMap F L q)).mpr
  intro z hz
  induction z using QuotientGroup.induction_on with
  | _ u =>
    change (QuotientGroup.mk (unitFieldMap F L u) : Lˣ ⧸ qPowers Lˣ q) = 1 at hz
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff (unitFieldMap F L u)).mp hz
    have hroot : ∃ b : L, b ^ q = algebraMap F L ((u : 𝓞 F) : F) := by
      refine ⟨(b : L), ?_⟩
      exact congrArg Units.val hb
    obtain ⟨v, hv⟩ := unit_qth_root_of_field_qth_root F q hq u
      (field_qth_root_of_coprime_degree F L q hc _ hroot)
    change (QuotientGroup.mk u : (𝓞 F)ˣ ⧸ qPowers (𝓞 F)ˣ q) = 1
    exact (QuotientGroup.eq_one_iff u).mpr ⟨v, hv⟩

end Catalan.UnitQuotient
namespace Catalan.A3

lemma F_unit_powerMap_B_injective (p q : ℕ) (hq : q.Prime) :
    Function.Injective (UnitQuotient.unitFieldPowerMap (F p) (Bsub p q) q) :=
  UnitQuotient.unitFieldPowerMap_injective (F p) (Bsub p q) q hq.pos
    (coprime_q_finrank_B p q hq)

end Catalan.A3
end
end


-- Catalan.Density.FixedRoot
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma unit_qth_root_of_all_aut_fix_unitRoot (p q : ℕ) [Fact q.Prime]
    (u : (𝓞 (F p))ˣ)
    (hfix : ∀ σ : Msub p q ≃ₐ[Bsub p q] Msub p q,
      σ (unitRoot p q (Fact.out : q.Prime).pos u) =
        unitRoot p q (Fact.out : q.Prime).pos u) :
    ∃ v : (𝓞 (F p))ˣ, v ^ q = u := by
  have hq : q.Prime := Fact.out
  have instFiniteMB : FiniteDimensional (Bsub p q) (Msub p q) :=
    finiteDimensional_Msub_over_B p q hq.pos
  have instGaloisMB : IsGalois (Bsub p q) (Msub p q) :=
    isGalois_Msub_over_B p q hq.pos
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := Bsub p q) (E := Msub p q) (unitRoot p q hq.pos u)).mpr hfix
  have hbq : b ^ q = algebraMap (F p) (Bsub p q) (((u : 𝓞 (F p)) : F p)) := by
    apply (algebraMap (Bsub p q) (Msub p q)).injective
    rw [map_pow, hb, unitRoot_pow]
    exact IsScalarTower.algebraMap_apply (F p) (Bsub p q) (Msub p q) _
  exact UnitQuotient.unit_qth_root_of_field_qth_root (F p) q hq.pos u
    (UnitQuotient.field_qth_root_of_coprime_degree (F p) (Bsub p q) q
      (coprime_q_finrank_B p q hq) _ ⟨b, hbq⟩)

end Catalan.A3
end
end


-- Catalan.Density.DualRight
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma kummerFunctional_right_nondegenerate (p q : ℕ) [Fact q.Prime]
    (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q)
    (hz : ∀ σ : Msub p q ≃ₐ[Bsub p q] Msub p q, kummerFunctional p q σ z = 0) :
    z = 0 := by
  induction z using QuotientGroup.induction_on with
  | _ u =>
    obtain ⟨v, hv⟩ := unit_qth_root_of_all_aut_fix_unitRoot p q u (by
      intro σ
      exact (kummerValue_eq_one_iff p q σ u).mp
        ((kummerFunctional_apply_eq_zero_iff p q σ u).mp (hz σ)))
    change (QuotientGroup.mk u : (𝓞 (F p))ˣ ⧸ UnitQuotient.qPowers (𝓞 (F p))ˣ q) = 1
    exact (QuotientGroup.eq_one_iff u).mpr ⟨v, hv⟩

end Catalan.A3
end
end


-- Catalan.Density.PerfectKummer
section
open NumberField
noncomputable section
namespace Catalan.A3
open UnitQuotient
variable (p q : ℕ) [Fact q.Prime]

local instance (priority := 10000) instZModSemiringPerfectKummer : Semiring (ZMod q) :=
  (inferInstance : Field (ZMod q)).toSemifield.toSemiring
local instance (priority := 10000) instZModSelfModulePerfect : Module (ZMod q) (ZMod q) :=
  Semiring.toModule
local instance (priority := 10000) instPrimePowerQuotientModulePerfect
    (B : Type*) [CommGroup B] : Module (ZMod q) (PowerQuotient B q) :=
  AddCommGroup.zmodModule (UnitQuotient.powerQuotient_exponent (B := B) q)

abbrev kummerGalCommGroup : CommGroup (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
  { (inferInstance : Group (Msub p q ≃ₐ[Bsub p q] Msub p q)) with
    mul_comm := fun σ τ => (kummerDualHom_injective p q)
      (by rw [map_mul, map_mul, mul_comm]) }

lemma kummerGal_pow_eq_one (σ : Msub p q ≃ₐ[Bsub p q] Msub p q) : σ ^ q = 1 := by
  apply kummerDualHom_injective p q
  rw [map_pow, map_one]
  change q • kummerFunctional p q σ = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_self, zero_smul]

noncomputable local instance instancePerfectKummer1KummerGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q)) := @kummerGalCommGroup


abbrev kummerGalModule : Module (ZMod q) (Additive (Msub p q ≃ₐ[Bsub p q] Msub p q)) :=
  AddCommGroup.zmodModule (fun σ => by
    change (Additive.toMul σ) ^ q = 1
    exact kummerGal_pow_eq_one p q _)

noncomputable local instance instancePerfectKummer2KummerGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q))) := @kummerGalModule


def kummerPairing : Additive (Msub p q ≃ₐ[Bsub p q] Msub p q) →ₗ[ZMod q]
    Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q) :=
  ({ toFun := fun σ => kummerFunctional p q (Additive.toMul σ)
     map_zero' := kummerFunctional_one p q
     map_add' := fun σ τ => kummerFunctional_mul p q (Additive.toMul σ) (Additive.toMul τ) } :
    Additive (Msub p q ≃ₐ[Bsub p q] Msub p q) →+
      Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q)).toZModLinearMap q

lemma kummerPairing_apply (σ : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (z : PowerQuotient (𝓞 (F p))ˣ q) :
    kummerPairing p q (Additive.ofMul σ) z = kummerFunctional p q σ z := rfl

lemma kummerPairing_isPerfect : LinearMap.IsPerfPair (kummerPairing p q) := by
  apply LinearMap.IsPerfPair.of_injective'
  · intro σ τ h
    apply Additive.toMul.injective
    apply kummerDualHom_injective p q
    have hfun : kummerFunctional p q (Additive.toMul σ) =
        kummerFunctional p q (Additive.toMul τ) := by
      apply LinearMap.ext
      intro z
      have hz := congrArg (fun F : Module.Dual (ZMod q)
          (PowerQuotient (𝓞 (F p))ˣ q) => F z) h
      simpa [kummerPairing] using hz
    change Multiplicative.ofAdd (kummerFunctional p q (Additive.toMul σ)) =
      Multiplicative.ofAdd (kummerFunctional p q (Additive.toMul τ))
    exact congrArg Multiplicative.ofAdd hfun
  · apply (injective_iff_map_eq_zero (kummerPairing p q).flip).mpr
    intro z hz
    apply kummerFunctional_right_nondegenerate p q z
    intro σ
    have hzσ := LinearMap.congr_fun hz (Additive.ofMul σ)
    simpa [kummerPairing_apply] using hzσ

def kummerDualEquiv : Additive (Msub p q ≃ₐ[Bsub p q] Msub p q) ≃ₗ[ZMod q]
    Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q) := by
  have instPerfect : LinearMap.IsPerfPair (kummerPairing p q) := kummerPairing_isPerfect p q
  exact (kummerPairing p q).toPerfPair

lemma kummerDualEquiv_apply (σ : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (z : PowerQuotient (𝓞 (F p))ˣ q) :
    kummerDualEquiv p q (Additive.ofMul σ) z = kummerFunctional p q σ z := rfl

lemma exists_kummer_aut_of_functional
    (f : Module.Dual (ZMod q) (PowerQuotient (𝓞 (F p))ˣ q)) :
    ∃ σ : Msub p q ≃ₐ[Bsub p q] Msub p q, kummerFunctional p q σ = f := by
  obtain ⟨σ, hσ⟩ := (kummerDualEquiv p q).surjective f
  refine ⟨Additive.toMul σ, ?_⟩
  apply LinearMap.ext
  intro z
  have hz := congrArg (fun F : Module.Dual (ZMod q)
      (PowerQuotient (𝓞 (F p))ˣ q) => F z) hσ
  change kummerDualEquiv p q (Additive.ofMul (Additive.toMul σ)) z = f z at hz
  simpa only [kummerDualEquiv_apply] using hz

end Catalan.A3
end
end


-- Catalan.Density.AbsoluteAction
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ)

def restrictToF (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q) : F p ≃ₐ[ℚ] F p := by
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  exact σ.restrictNormal (F p)

lemma restrictToF_commutes (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q) (a : F p) :
    algebraMap (F p) (Msub p q) (restrictToF p q hp σ a) =
      σ (algebraMap (F p) (Msub p q) a) := by
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  exact AlgEquiv.restrictNormal_commutes σ (F p) a

lemma restrictToF_inv (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q) :
    restrictToF p q hp σ⁻¹ = (restrictToF p q hp σ)⁻¹ := by
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  exact map_inv (AlgEquiv.restrictNormalHom (F p)) σ

lemma restrictToF_unitAction (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (u : (𝓞 (F p))ˣ) :
    σ (algebraMap (F p) (Msub p q) ((u : 𝓞 (F p)) : F p)) =
      algebraMap (F p) (Msub p q)
        (((Circular.unitAction p (F p) (restrictToF p q hp σ) u : (𝓞 (F p))ˣ) : 𝓞 (F p)) : F p) := by
  rw [Circular.unitAction_coe, restrictToF_commutes]

variable [Fact q.Prime]

def conjugateKummer (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) : Msub p q ≃ₐ[Bsub p q] Msub p q := by
  have instGaloisB : IsGalois ℚ (Bsub p q) := isGalois_Bsub_rat p q hp (Fact.out : q.Prime).pos
  exact Kummer.conjugateOver ℚ (Bsub p q) (Msub p q) σ τ

lemma conjugateKummer_apply (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) (x : Msub p q) :
    conjugateKummer p q hp σ τ x = σ (τ (σ⁻¹ x)) := rfl

lemma conjugateKummer_eq_self_of_commute (hp : 0 < p)
    (σ : Msub p q ≃ₐ[ℚ] Msub p q) (τ : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (h : σ * τ.restrictScalars ℚ = τ.restrictScalars ℚ * σ) :
    conjugateKummer p q hp σ τ = τ := by
  have instGaloisB : IsGalois ℚ (Bsub p q) := isGalois_Bsub_rat p q hp (Fact.out : q.Prime).pos
  exact Kummer.conjugateOver_eq_self_of_commute ℚ (Bsub p q) (Msub p q) σ τ h

end Catalan.A3
end
end


-- ValuedFieldTheory.LocalField.NormUnits
section
namespace LocalFieldTheory

noncomputable section

universe u v w

variable (K : Type u) (L : Type v)
variable [Field K] [Field L] [Algebra K L]

def normUnits : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K)

@[simp]
theorem normUnits_apply_coe (x : Lˣ) :
    ((normUnits K L x : Kˣ) : K) = Algebra.norm K (x : L) :=
  rfl

theorem normUnits_tower
    (K : Type u) (M : Type v) (L : Type w)
    [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [Module.Free M L] (x : Lˣ) :
    normUnits K M (normUnits M L x) = normUnits K L x := by
  apply Units.ext
  exact Algebra.norm_norm

end

end LocalFieldTheory
end

